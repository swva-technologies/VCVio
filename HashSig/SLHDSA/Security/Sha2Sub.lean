/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2World

/-!
# The signer's hash calls as single queries

Over the roles, `H_msg` is an `hmsg` query for the digest followed by one `hmsg` query per MGF1
block, and `PRF_msg` is an `inner` query followed by an `outer` query. This module splits each
such call of the scheme into sub-queries, the signer queries `Sha2SigQuery`, each of which a world
over the roles answers with one fresh draw at most:

* `dig x`: the digest query of `H_msg x`, with no answer;
* `blk x c`: the part of `H_msg x` held by MGF1 block `c`, of `sha2SliceLen vp c` bytes;
* `inner y`: the inner HMAC query of `PRF_msg y`, with no answer;
* `outer y`: `PRF_msg y`.

`sha2SubImpl` writes each typed query of the scheme as a program of signer queries, and
`sha2W1SubImpl` answers the signer queries over the roles. A `blk x c` query reads the digest of
`x` again, which the random oracle of the roles answers from its cache, so the split program has
the distribution of the role world (`run_simulateQ_sha2W1Impl_evalDistEq`).

## Main statements

* `bytesOfList_flatten_zipWith_prefixBytes`: the parts of the MGF1 blocks, cut to their slices,
  make up the `m` bytes of `H_msg`.
* `run_simulateQ_romImpl_mapM_roQuery_of_cached`: queries at a cached point of a lazy random
  oracle can be dropped.
* `run_simulateQ_sha2W1Impl_evalDistEq`: the role world on the common interface has the
  distribution of the split program under `sha2W1SubImpl`.
-/

public section

open OracleComp OracleSpec SignatureAlg

namespace SLHDSA.Security

open Concrete

variable (vp : ValidatedParams)

/-! ## The signer queries -/

/-- The length of the part of `H_msg` held by MGF1 block `c`: the digest length, except at the
last block. -/
@[expose] def sha2SliceLen (c : ℕ) : ℕ := min (sha2Dl vp) (vp.params.m - c * sha2Dl vp)

/-- An input of `H_msg`: `(R, PK.seed, PK.root, M)`. -/
abbrev Sha2HmsgIn := Bytes vp.params.n × Bytes vp.params.n × Bytes vp.params.n × List Byte

/-- An input of `PRF_msg`. -/
abbrev Sha2PrfIn := PrfMsgQuery (sha2Core vp).SkPrf (sha2Core vp).Y

instance : DecidableEq (Sha2PrfIn vp) :=
  inferInstanceAs (DecidableEq (PrfMsgQuery (Bytes vp.params.n) (Bytes vp.params.n)))

/-- **The signer queries**: the tweakable hash, and the steps of `H_msg` and `PRF_msg` over the
roles. -/
inductive Sha2SigQuery where
  /-- A tweakable-hash query. -/
  | thash (pkSeed : Bytes vp.params.n) (adrsKey : Bytes 22) (xs : List (Bytes vp.params.n))
  /-- The digest step of `H_msg x`. -/
  | dig (x : Sha2HmsgIn vp)
  /-- The part of `H_msg x` held by MGF1 block `c`, one of the blocks `H_msg` reads. -/
  | blk (x : Sha2HmsgIn vp) (c : ℕ) (hc : c < sha2MgfBlocks vp)
  /-- The inner HMAC step of `PRF_msg y`. -/
  | inner (y : Sha2PrfIn vp)
  /-- `PRF_msg y`. -/
  | outer (y : Sha2PrfIn vp)
  deriving DecidableEq

/-- The answer of a signer query. -/
@[expose] def Sha2SigQuery.Range : Sha2SigQuery vp → Type
  | .thash .. => Bytes vp.params.n
  | .dig _ => Unit
  | .blk _ c _ => Bytes (sha2SliceLen vp c)
  | .inner _ => Unit
  | .outer _ => Bytes vp.params.n

/-- The oracles of the signer queries. -/
abbrev sha2SigSpec : OracleSpec (Sha2SigQuery vp) := OracleSpec.ofFn (Sha2SigQuery.Range vp)

/-- The interface of the split program: uniform draws, the signer queries, and the roles. -/
abbrev sha2SubSpec := unifSpec + (sha2SigSpec vp + sha2RoleSpec vp)

/-- The digest string of an input of `H_msg`, as an `hmsg` role. -/
@[expose] def sha2DigRole (x : Sha2HmsgIn vp) : Sha2Role vp :=
  .hmsg x.1 x.2.1 (x.2.2.1.toList ++ x.2.2.2)

/-- The MGF1 string of block `c` at the digest `d`, as an `hmsg` role. -/
@[expose] def sha2BlkRole (x : Sha2HmsgIn vp) (d : Bytes (sha2Dl vp)) (c : ℕ) : Sha2Role vp :=
  .hmsg x.1 x.2.1 (d.toList ++ mgfCounter c)

/-- A `blk` signer query. -/
@[expose] noncomputable def sigBlkQuery (x : Sha2HmsgIn vp) (c : ℕ)
    (hc : c < sha2MgfBlocks vp) :
    OracleComp (sha2SigSpec vp) (Bytes (sha2SliceLen vp c)) :=
  query (spec := sha2SigSpec vp) (.blk x c hc)

/-- **A typed query of the scheme as signer queries.** -/
@[expose] noncomputable def sha2SubImpl :
    QueryImpl (hashSpec (sha2Core vp)) (OracleComp (sha2SigSpec vp)) where
  toFun t :=
    match t with
    | .inl (.thash s k xs) =>
        (query (spec := sha2SigSpec vp) (.thash s k xs) : OracleComp _ (Bytes vp.params.n))
    | .inl (.hmsg r s root msg) => do
        let _ ← (query (spec := sha2SigSpec vp) (.dig (r, s, root, msg)) : OracleComp _ Unit)
        let bs ← (List.range (sha2MgfBlocks vp)).attach.mapM fun c =>
          Vector.toList <$> sigBlkQuery vp (r, s, root, msg) c.1 (List.mem_range.1 c.2)
        pure (bytesOfList vp.params.m bs.flatten)
    | .inr y => do
        let _ ← (query (spec := sha2SigSpec vp) (.inner y) : OracleComp _ Unit)
        (query (spec := sha2SigSpec vp) (.outer y) : OracleComp _ (Bytes vp.params.n))

/-- The common interface written over the split interface. -/
@[expose] noncomputable def sha2SubCommonImpl :
    QueryImpl (sha2CommonSpec vp) (OracleComp (sha2SubSpec vp)) where
  toFun
  | .inl n => (query (spec := sha2SubSpec vp) (.inl n) : OracleComp _ (Fin (n + 1)))
  | .inr (.inl t) => simulateQ (QueryImpl.ofLift (sha2SigSpec vp) (OracleComp (sha2SubSpec vp)))
      (sha2SubImpl vp t)
  | .inr (.inr j) =>
      (query (spec := sha2SubSpec vp) (.inr (.inr j)) : OracleComp _ ((sha2RoleSpec vp).Range j))

/-- The split interface passes a uniform draw through. -/
theorem sha2SubCommonImpl_apply_inl (n : ℕ) :
    sha2SubCommonImpl vp (.inl n) =
      (query (spec := sha2SubSpec vp) (.inl n) : OracleComp _ (Fin (n + 1))) := rfl

/-- **The signer queries over the roles.** -/
@[expose] noncomputable def sha2SigRoleImpl :
    QueryImpl (sha2SubSpec vp) (OracleComp (unifSpec + sha2RoleSpec vp)) where
  toFun
  | .inl n => (query (spec := unifSpec + sha2RoleSpec vp) (.inl n) : OracleComp _ (Fin (n + 1)))
  | .inr (.inl (.thash s k xs)) =>
      (query (spec := sha2RoleSpec vp) (.thash s k xs) :
        OracleComp (unifSpec + sha2RoleSpec vp) (Bytes vp.params.n))
  | .inr (.inl (.dig x)) => do
      let _ ← hmsgQuery vp x.1 x.2.1 (x.2.2.1.toList ++ x.2.2.2)
      pure ()
  | .inr (.inl (.blk x c _)) => do
      let d ← hmsgQuery vp x.1 x.2.1 (x.2.2.1.toList ++ x.2.2.2)
      let b ← hmsgQuery vp x.1 x.2.1 (d.toList ++ mgfCounter c)
      pure (prefixBytes (sha2SliceLen vp c) b)
  | .inr (.inl (.inner y)) => do
      let _ ← innerQuery vp y.skPrf y.optRand y.msg
      pure ()
  | .inr (.inl (.outer y)) => do
      let e ← innerQuery vp y.skPrf y.optRand y.msg
      outerQuery vp y.skPrf e
  | .inr (.inr j) =>
      (query (spec := unifSpec + sha2RoleSpec vp) (.inr j) :
        OracleComp _ ((sha2RoleSpec vp).Range j))

/-- The signer queries over the roles pass a uniform draw through. -/
theorem sha2SigRoleImpl_apply_inl (n : ℕ) :
    sha2SigRoleImpl vp (.inl n) =
      (query (spec := unifSpec + sha2RoleSpec vp) (.inl n) : OracleComp _ (Fin (n + 1))) := rfl

/-- **The role world on the split interface.** -/
@[expose] noncomputable def sha2W1SubImpl :
    QueryImpl (sha2SubSpec vp) (StateT (sha2RoleSpec vp).QueryCache ProbComp) :=
  (sha2RoleSpec vp).romImpl ∘ₛ sha2SigRoleImpl vp

/-! ## Repeated queries of a lazy random oracle -/

section repeated

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} [∀ t, SampleableType (spec.Range t)]

/-- A query of the random oracle model at a point. -/
abbrev roQuery (t : ι) : OracleComp (unifSpec + spec) (spec.Range t) :=
  query (spec := unifSpec + spec) (.inr t)

/-- Simulating a query of the random oracle model is the handler's answer. -/
theorem simulateQ_romImpl_roQuery (t : ι) :
    simulateQ spec.romImpl (roQuery t) = spec.randomOracle t := by
  simp [roQuery]

/-- A query at a cached point returns the cached answer and leaves the cache unchanged. -/
theorem run_simulateQ_romImpl_roQuery_bind_of_cached {β : Type} {c : spec.QueryCache} {t : ι}
    {a : spec.Range t} (h : c t = some a) (g : spec.Range t → OracleComp (unifSpec + spec) β) :
    (simulateQ spec.romImpl (roQuery t >>= g)).run c = (simulateQ spec.romImpl (g a)).run c := by
  rw [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_roQuery,
    randomOracle.run_eq, h, pure_bind]

/-- After a query, the cache holds its answer. -/
theorem cache_apply_of_mem_support_randomOracle_run {t : ι} {c : spec.QueryCache}
    {z : spec.Range t × spec.QueryCache} (hz : z ∈ support ((spec.randomOracle t).run c)) :
    z.2 t = some z.1 := by
  rw [randomOracle.run_eq] at hz
  cases h : c t with
  | some u =>
      rw [h] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact h
  | none =>
      rw [h] at hz
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact QueryCache.cacheQuery_self _ _ _

/-- **Querying a point twice is querying it once.** -/
theorem run_simulateQ_romImpl_roQuery_roQuery {β : Type} (c : spec.QueryCache) (t : ι)
    (g : spec.Range t → spec.Range t → OracleComp (unifSpec + spec) β) :
    (simulateQ spec.romImpl (roQuery t >>= fun a => roQuery t >>= g a)).run c =
      (simulateQ spec.romImpl (roQuery t >>= fun a => g a a)).run c := by
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind,
    simulateQ_romImpl_roQuery, randomOracle.run_eq]
  cases h : c t with
  | some a =>
      simp only [pure_bind]
      exact run_simulateQ_romImpl_roQuery_bind_of_cached h (g a)
  | none =>
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun u => ?_
      exact run_simulateQ_romImpl_roQuery_bind_of_cached (QueryCache.cacheQuery_self _ _ _) (g u)

/-- **Queries at a cached point inside a list of programs.** From a cache holding `a` at `t`,
running programs that each first query `t` is running them with `a` in place of the answer. -/
theorem run_simulateQ_romImpl_mapM_roQuery_of_cached {α β : Type} {t : ι} {a : spec.Range t}
    (f : α → spec.Range t → OracleComp (unifSpec + spec) β) (l : List α) {c : spec.QueryCache}
    (h : c t = some a) :
    (simulateQ spec.romImpl (l.mapM fun x => roQuery t >>= f x)).run c =ᵈ
      (simulateQ spec.romImpl (l.mapM fun x => f x a)).run c := by
  induction l generalizing c with
  | nil => exact EvalDistEq.refl _
  | cons x l ih =>
      rw [List.mapM_cons, List.mapM_cons, simulateQ_bind, StateT.run_bind, simulateQ_bind,
        StateT.run_bind, simulateQ_bind, StateT.run_bind, simulateQ_romImpl_roQuery,
        randomOracle.run_eq, h, pure_bind]
      refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
      rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
      refine EvalDistEq.bind_congr ?_ fun _ => EvalDistEq.refl _
      exact ih (QueryCache.le_def.1
        (le_snd_of_mem_support_run_unifFwdImpl_add_withCaching _ _ hz) h)

end repeated

/-! ## The parts of the MGF1 blocks -/

/-- The first `m` bytes of a concatenation of blocks of `k` bytes are the concatenation of the
first `m - i k` bytes of each block `i`. -/
theorem take_flatten_eq_flatten_mapIdx {k : ℕ} (L : List (List Byte))
    (hL : ∀ l ∈ L, l.length = k) (m : ℕ) :
    L.flatten.take m = (L.mapIdx fun i l => l.take (m - i * k)).flatten := by
  induction L generalizing m with
  | nil => simp
  | cons l L ih =>
      rw [List.flatten_cons, List.take_append, List.mapIdx_cons, List.flatten_cons,
        hL l (by simp), Nat.zero_mul, Nat.sub_zero, ih (fun l hl => hL l (by simp [hl]))]
      congr 2
      congr 1
      funext i l
      rw [Nat.sub_sub, Nat.add_mul, Nat.one_mul, Nat.add_comm k]

/-- The first bytes of the blocks from index `j` on, cut at `m`, are the parts of the blocks. -/
theorem flatten_zipWith_take_range' {k : ℕ} (m : ℕ) :
    ∀ (bs : List (Bytes k)) (j B : ℕ), m ≤ (j + B) * k →
      (List.zipWith (fun c (b : Bytes k) => b.toList.take (m - c * k)) (List.range' j B) bs).flatten
        = ((bs.map Vector.toList).flatten).take (m - j * k)
  | [], _, _, _ => by simp
  | b :: bs, j, 0, h => by
      have : m - j * k = 0 := by simp at h; omega
      simp [this]
  | b :: bs, j, B + 1, h => by
      rw [List.range'_succ, List.zipWith_cons_cons, List.flatten_cons, List.map_cons,
        List.flatten_cons, List.take_append, Vector.length_toList,
        flatten_zipWith_take_range' m bs (j + 1) B
          (by rw [show j + 1 + B = j + (B + 1) by omega]; exact h),
        Nat.add_mul, Nat.one_mul, Nat.sub_sub]

variable {vp} in
/-- The blocks of MGF1 cover `m` bytes. -/
theorem le_sha2MgfBlocks_mul : vp.params.m ≤ sha2MgfBlocks vp * sha2Dl vp := by
  simp only [sha2MgfBlocks, sha2Dl]
  have hdl := (thirtyTwo_le_sha2DigestLen (sha2Wide vp)).1
  have h1 := Nat.div_add_mod (vp.params.m + sha2DigestLen (sha2Wide vp) - 1)
    (sha2DigestLen (sha2Wide vp))
  have h2 := Nat.mod_lt (vp.params.m + sha2DigestLen (sha2Wide vp) - 1)
    (show 0 < sha2DigestLen (sha2Wide vp) by omega)
  rw [Nat.mul_comm]
  omega

variable {vp} in
/-- **The parts of the MGF1 blocks are the first `m` bytes of the blocks.** -/
theorem bytesOfList_flatten_zipWith_prefixBytes (bs : List (Bytes (sha2Dl vp))) :
    bytesOfList vp.params.m (List.zipWith (fun c (b : Bytes (sha2Dl vp)) =>
        (prefixBytes (sha2SliceLen vp c) b).toList) (List.range (sha2MgfBlocks vp)) bs).flatten =
      bytesOfList vp.params.m (bs.map Vector.toList).flatten := by
  have hz : (fun c (b : Bytes (sha2Dl vp)) => (prefixBytes (sha2SliceLen vp c) b).toList) =
      fun c b => b.toList.take (vp.params.m - c * sha2Dl vp) := by
    funext c b
    rw [sha2SliceLen, toList_prefixBytes_of_le (min_le_left _ _), ← List.take_take,
      List.take_of_length_le (by simp)]
  rw [hz, List.range_eq_range', flatten_zipWith_take_range' vp.params.m bs 0 _
    (by simpa using le_sha2MgfBlocks_mul), Nat.zero_mul, Nat.sub_zero, bytesOfList_take]

/-- Running programs over a list with a post-processing that depends on the element. -/
theorem list_mapM_map {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type}
    (l : List α) (h : α → m β) (g : α → β → γ) :
    l.mapM (fun c => g c <$> h c) = (fun bs => List.zipWith g l bs) <$> l.mapM h := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.mapM_cons, ih]
/-! ## The split program has the distribution of the role world -/

/-- The role queries as queries of the random oracle model of the roles. -/
theorem hmsgQuery_eq_roQuery (r s : Bytes vp.params.n) (rest : List Byte) :
    hmsgQuery vp r s rest = roQuery (spec := sha2RoleSpec vp) (.hmsg r s rest) := rfl

theorem innerQuery_eq_roQuery (k o : Bytes vp.params.n) (msg : List Byte) :
    innerQuery vp k o msg = roQuery (spec := sha2RoleSpec vp) (.inner k o msg) := rfl

theorem outerQuery_eq_roQuery (k : Bytes vp.params.n) (e : Bytes (sha2Dl vp)) :
    outerQuery vp k e = roQuery (spec := sha2RoleSpec vp) (.outer k e) := rfl

/-- The signer queries alone, over the roles. -/
@[expose] noncomputable def sha2SigOnlyImpl :
    QueryImpl (sha2SigSpec vp) (OracleComp (unifSpec + sha2RoleSpec vp)) where
  toFun q := sha2SigRoleImpl vp (.inr (.inl q))

/-- A signer query over the roles. -/
theorem sha2SigOnlyImpl_apply (q : Sha2SigQuery vp) :
    sha2SigOnlyImpl vp q = sha2SigRoleImpl vp (.inr (.inl q)) := rfl

variable {vp}

theorem sha2W1SubImpl_compose_ofLift :
    sha2W1SubImpl vp ∘ₛ QueryImpl.ofLift (sha2SigSpec vp) (OracleComp (sha2SubSpec vp)) =
      (sha2RoleSpec vp).romImpl ∘ₛ sha2SigOnlyImpl vp := by
  ext q : 1
  simp only [sha2W1SubImpl, QueryImpl.apply_compose, QueryImpl.ofLift_apply]
  erw [simulateQ_spec_query]
  rfl

/-- `PRF_msg` split into its two HMAC steps has the distribution of `PRF_msg` over the roles. -/
theorem run_simulateQ_romImpl_sigOnly_prf (y : Sha2PrfIn vp) (c : (sha2RoleSpec vp).QueryCache) :
    (simulateQ (sha2RoleSpec vp).romImpl (simulateQ (sha2SigOnlyImpl vp)
        (sha2SubImpl vp (.inr y)))).run c =
      (simulateQ (sha2RoleSpec vp).romImpl (sha2RoleHashImpl vp (.inr y))).run c := by
  have hp : simulateQ (sha2SigOnlyImpl vp) (sha2SubImpl vp (.inr y)) =
      roQuery (spec := sha2RoleSpec vp) (.inner y.skPrf y.optRand y.msg) >>= fun _ =>
        roQuery (spec := sha2RoleSpec vp) (.inner y.skPrf y.optRand y.msg) >>= fun e =>
          outerQuery vp y.skPrf e := by
    change simulateQ (sha2SigOnlyImpl vp) ((query (spec := sha2SigSpec vp) (.inner y) :
      OracleComp _ Unit) >>= fun _ => (query (spec := sha2SigSpec vp) (.outer y) :
        OracleComp _ (Bytes vp.params.n))) = _
    rw [simulateQ_bind]
    erw [simulateQ_spec_query, simulateQ_spec_query]
    simp only [sha2SigOnlyImpl, sha2SigRoleImpl]
    rfl
  have hq : sha2RoleHashImpl vp (.inr y) =
      roQuery (spec := sha2RoleSpec vp) (.inner y.skPrf y.optRand y.msg) >>= fun e =>
        outerQuery vp y.skPrf e := rfl
  rw [hp, hq]
  exact run_simulateQ_romImpl_roQuery_roQuery c (.inner y.skPrf y.optRand y.msg)
    fun _ (e : Bytes (sha2Dl vp)) => outerQuery vp y.skPrf e

theorem simulateQ_romImpl_hmsgQuery (r s : Bytes vp.params.n) (rest : List Byte) :
    simulateQ (sha2RoleSpec vp).romImpl (hmsgQuery vp r s rest) =
      (sha2RoleSpec vp).randomOracle (.hmsg r s rest) :=
  simulateQ_romImpl_roQuery _

/-- The digest query, then the MGF1 queries each preceded by the digest query again and cut to
their slice, has the distribution of `H_msg` over the roles. -/
theorem run_simulateQ_romImpl_split_hmsg (r s root : Bytes vp.params.n) (msg : List Byte)
    (c : (sha2RoleSpec vp).QueryCache) :
    (simulateQ (sha2RoleSpec vp).romImpl
        (hmsgQuery vp r s (root.toList ++ msg) >>= fun _ =>
          (List.range (sha2MgfBlocks vp)).mapM (fun c =>
            hmsgQuery vp r s (root.toList ++ msg) >>= fun d =>
                (fun (b : Bytes (sha2Dl vp)) => (prefixBytes (sha2SliceLen vp c) b).toList) <$>
                  hmsgQuery vp r s (d.toList ++ mgfCounter c)) >>= fun bs =>
            pure (bytesOfList vp.params.m bs.flatten))).run c =ᵈ
      (simulateQ (sha2RoleSpec vp).romImpl (sha2RoleHmsg vp r s root msg)).run c := by
  simp only [sha2RoleHmsg, simulateQ_bind, simulateQ_romImpl_hmsgQuery]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  have hc := cache_apply_of_mem_support_randomOracle_run hz
  refine ((run_simulateQ_romImpl_mapM_roQuery_of_cached (t := .hmsg r s (root.toList ++ msg))
    (fun c (d : Bytes (sha2Dl vp)) =>
      (fun (b : Bytes (sha2Dl vp)) => (prefixBytes (sha2SliceLen vp c) b).toList) <$>
        hmsgQuery vp r s (d.toList ++ mgfCounter c)) _ hc).bind_left _).trans ?_
  rw [list_mapM_map, simulateQ_map, StateT.run_map, bind_map_left]
  simp only [simulateQ_pure, bytesOfList_flatten_zipWith_prefixBytes]
  exact EvalDistEq.rfl

/-- `H_msg` split into its digest step and the parts of its MGF1 blocks has the distribution of
`H_msg` over the roles. -/
theorem run_simulateQ_romImpl_sigOnly_hmsg (r s root : Bytes vp.params.n) (msg : List Byte)
    (c : (sha2RoleSpec vp).QueryCache) :
    (simulateQ (sha2RoleSpec vp).romImpl (simulateQ (sha2SigOnlyImpl vp)
        (sha2SubImpl vp (.inl (.hmsg r s root msg))))).run c =ᵈ
      (simulateQ (sha2RoleSpec vp).romImpl (sha2RoleHashImpl vp (.inl (.hmsg r s root msg)))).run
        c := by
  have hp : simulateQ (sha2SigOnlyImpl vp) (sha2SubImpl vp (.inl (.hmsg r s root msg))) =
      hmsgQuery vp r s (root.toList ++ msg) >>= fun _ =>
        (List.range (sha2MgfBlocks vp)).mapM (fun c =>
          hmsgQuery vp r s (root.toList ++ msg) >>= fun d =>
            (fun (b : Bytes (sha2Dl vp)) => (prefixBytes (sha2SliceLen vp c) b).toList) <$>
              hmsgQuery vp r s (d.toList ++ mgfCounter c)) >>= fun bs =>
          pure (bytesOfList vp.params.m bs.flatten) := by
    change simulateQ (sha2SigOnlyImpl vp) (((query (spec := sha2SigSpec vp) (.dig (r, s, root, msg))
      : OracleComp _ Unit)) >>= fun _ => (List.range (sha2MgfBlocks vp)).attach.mapM (fun c =>
        Vector.toList <$> sigBlkQuery vp (r, s, root, msg) c.1 (List.mem_range.1 c.2)) >>= fun bs =>
            pure (bytesOfList vp.params.m bs.flatten)) = _
    rw [simulateQ_bind]
    erw [simulateQ_spec_query]
    simp only [simulateQ_bind, simulateQ_list_mapM, simulateQ_pure]
    have hb : ∀ a ha, simulateQ (sha2SigOnlyImpl vp) (Vector.toList <$>
        sigBlkQuery vp (r, s, root, msg) a (List.mem_range.1 ha)) =
        hmsgQuery vp r s (root.toList ++ msg) >>= fun d =>
          (fun (b : Bytes (sha2Dl vp)) => (prefixBytes (sha2SliceLen vp a) b).toList) <$>
            hmsgQuery vp r s (d.toList ++ mgfCounter a) := by
      intro a ha
      rw [simulateQ_map, sigBlkQuery]
      erw [simulateQ_spec_query]
      simp only [sha2SigOnlyImpl, sha2SigRoleImpl]
      rfl
    rw [List.mapM_subtype hb, List.unattach_attach]
    rfl
  have hr : sha2RoleHashImpl vp (.inl (.hmsg r s root msg)) = sha2RoleHmsg vp r s root msg := rfl
  rw [hp, hr]
  exact run_simulateQ_romImpl_split_hmsg r s root msg c

/-- **The signer's sub-steps leave the role world's distribution unchanged**: running a program of
the common interface in the role world has the distribution of running its signer sub-steps in the
random oracle model of the roles. -/
theorem run_simulateQ_sha2W1Impl_evalDistEq {α : Type} (P : OracleComp (sha2CommonSpec vp) α)
    (c : (sha2RoleSpec vp).QueryCache) :
    (simulateQ (sha2W1Impl vp) P).run c =ᵈ
      (simulateQ (sha2W1SubImpl vp) (simulateQ (sha2SubCommonImpl vp) P)).run c := by
  rw [← QueryImpl.simulateQ_compose]
  refine evalDistEq_simulateQ_run _ _ (fun q c => ?_) P c
  rcases q with n | t | j
  · simp only [sha2W1Impl, QueryImpl.apply_compose, sha2CommonImpl, sha2SubCommonImpl]
    erw [simulateQ_spec_query]
  · simp only [sha2W1Impl, QueryImpl.apply_compose, sha2CommonImpl, sha2SubCommonImpl,
      ← QueryImpl.simulateQ_compose, sha2W1SubImpl_compose_ofLift]
    rw [QueryImpl.simulateQ_compose]
    rcases t with (⟨s, k, xs⟩ | ⟨r, s, root, msg⟩) | y
    · simp only [sha2SubImpl, sha2RoleHashImpl_apply, sha2SigOnlyImpl,
        sha2SigRoleImpl]
      exact EvalDistEq.rfl
    · exact (run_simulateQ_romImpl_sigOnly_hmsg r s root msg c).symm
    · rw [run_simulateQ_romImpl_sigOnly_prf]
  · simp only [sha2W1Impl, QueryImpl.apply_compose, sha2CommonImpl, sha2SubCommonImpl,
      simulateQ_HasQuery_query, sha2W1SubImpl, sha2SigRoleImpl]
    exact EvalDistEq.rfl

end SLHDSA.Security
