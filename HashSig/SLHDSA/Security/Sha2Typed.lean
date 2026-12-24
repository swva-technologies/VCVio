/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Extra
public import HashSig.SLHDSA.Security.Sha2Split
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# The simulated world of the SHA-2 roles is the typed random oracle model

The simulated world of the SHA-2 roles keeps two kinds of tables in one random oracle on the
extended interface `sha2ExtSpec`: the tables the three typed oracles of the random-oracle scheme
already answer (the tweakable hash, `H_msg` and `PRF_msg`) and the tables only the simulation
reads. This file splits them.

* `sha2TypedExtImpl` answers the extended interface with the typed oracles of `hashSpec` where
  it can: role `thash` queries by the typed tweakable hash, MGF1 block `c < B` of the `H_msg`
  input `x` by part `c` of the typed `H_msg` answer at `x`, and outer HMAC reads by the typed
  `PRF_msg`. Every other entry lives in a private lazy table in its state.
* `sha2TouchImpl` is the extended random oracle that reads every block of an `H_msg` row before
  any one of them.
* `map_run_simulateQ_sha2TypedExtWorld`: on every program, the typed world, with its private
  table merged into the typed caches by `sha2Merge`, has the law of the touching world.
* `fst_map_run_simulateQ_sha2TouchWorld`: the extra block reads of the touching world leave the
  law of the result unchanged.

The row of an `H_msg` input is uniform: `run_simulateQ_romImpl_mapM_extBl_range` reads `B`
uncached blocks as one uniform string of `B` blocks, cut by `chopList` (`Sha2Split`).
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.Concrete

instance (p : Params) : DecidableEq (sha2RomPrimitives p).PkSeed :=
  inferInstanceAs (DecidableEq (Bytes p.n))
instance (p : Params) : DecidableEq (sha2RomPrimitives p).SkPrf :=
  inferInstanceAs (DecidableEq (Bytes p.n))
instance (p : Params) : DecidableEq (sha2RomPrimitives p).AdrsKey :=
  inferInstanceAs (DecidableEq (Bytes 22))

end SLHDSA.Concrete

namespace SLHDSA.Security

open Concrete

variable (vp : ValidatedParams)

/-! ## The parts of an `H_msg` value -/

/-- The lengths of the parts of the MGF1 blocks that `H_msg` keeps. -/
@[expose] def sha2BlkLens : List ℕ := (List.range (sha2MgfBlocks vp)).map (sha2SliceLen vp)

/-- The part of an `H_msg` value held by MGF1 block `c`. -/
@[expose] def sha2HmsgPart (c : ℕ) (v : Bytes vp.params.m) : Bytes (sha2SliceLen vp c) :=
  bytesOfList _ (v.toList.drop (c * sha2Dl vp))

variable {vp}

/-- The lengths `min d (m - c d)` of the blocks from `j` on add up to what is left of `m`, at most
`k d`. -/
theorem sum_map_range'_min (m d : ℕ) : ∀ j k : ℕ,
    ((List.range' j k).map fun c => min d (m - c * d)).sum = min (m - j * d) (k * d)
  | _, 0 => by simp
  | j, k + 1 => by
      rw [List.range'_succ, List.map_cons, List.sum_cons, sum_map_range'_min m d (j + 1) k,
        Nat.succ_mul, Nat.succ_mul]
      omega

/-- The parts of the blocks add up to `m`. -/
theorem sum_sha2BlkLens : (sha2BlkLens vp).sum = vp.params.m := by
  rw [sha2BlkLens, List.range_eq_range']
  change ((List.range' 0 _).map fun c => min (sha2Dl vp) (vp.params.m - c * sha2Dl vp)).sum = _
  rw [sum_map_range'_min, Nat.zero_mul, Nat.sub_zero]
  exact min_eq_left le_sha2MgfBlocks_mul

/-- The bytes of a part. -/
theorem toList_sha2HmsgPart (c : ℕ) (v : Bytes vp.params.m) :
    (sha2HmsgPart vp c v).toList = (v.toList.drop (c * sha2Dl vp)).take (sha2SliceLen vp c) :=
  toList_bytesOfList_of_le (by simp [sha2SliceLen])

/-- Cutting the bytes of a value after `j` blocks at the lengths of the blocks from `j` on gives
the parts of those blocks. -/
theorem chopList_drop_range' {w : List Byte} (hw : w.length = vp.params.m) : ∀ j k : ℕ,
    chopList ((List.range' j k).map (sha2SliceLen vp)) (w.drop (j * sha2Dl vp)) =
      (List.range' j k).map fun c => (w.drop (c * sha2Dl vp)).take (sha2SliceLen vp c)
  | _, 0 => by simp
  | j, k + 1 => by
      rw [List.range'_succ, List.map_cons, chopList_cons, List.map_cons, List.drop_drop]
      congr 1
      rw [← chopList_drop_range' hw (j + 1) k]
      congr 1
      by_cases h : j * sha2Dl vp + sha2Dl vp ≤ vp.params.m
      · rw [sha2SliceLen, min_eq_left (by omega), Nat.succ_mul]
      · rw [List.drop_eq_nil_of_le (by rw [hw, sha2SliceLen]; omega),
          List.drop_eq_nil_of_le (by rw [hw, Nat.succ_mul]; omega)]

/-- The bytes of a value cut at the lengths of the blocks are the parts of the blocks. -/
theorem chopList_sha2BlkLens (v : Bytes vp.params.m) :
    chopList (sha2BlkLens vp) v.toList =
      (List.range (sha2MgfBlocks vp)).map fun c => (sha2HmsgPart vp c v).toList := by
  have h := chopList_drop_range' (vp := vp) (w := v.toList) (by simp) 0 (sha2MgfBlocks vp)
  rw [Nat.zero_mul, List.drop_zero, ← List.range_eq_range'] at h
  rw [sha2BlkLens, h]
  simp only [toList_sha2HmsgPart]

/-- **The parts of a value make it up.** -/
theorem bytesOfList_flatten_sha2HmsgPart (v : Bytes vp.params.m) :
    bytesOfList vp.params.m
        ((List.range (sha2MgfBlocks vp)).map fun c => (sha2HmsgPart vp c v).toList).flatten =
      v := by
  rw [← chopList_sha2BlkLens, flatten_chopList, sum_sha2BlkLens,
    List.take_of_length_le (by simp), bytesOfList_toList]

/-! ## The oracles of the simulated world answered by the typed oracles -/

variable (vp)

/-- The typed `H_msg` query of an input. -/
@[expose] def sha2HmsgIdx (x : Sha2HmsgIn vp) : (hashSpec (sha2Core vp)).Domain :=
  .inl (.hmsg x.1 x.2.1 x.2.2.1 x.2.2.2)

/-- The typed tweakable-hash query at a public seed, an address key and input blocks. -/
@[expose] def sha2ThashIdx (s : Bytes vp.params.n) (k : Bytes 22)
    (xs : List (Bytes vp.params.n)) : (hashSpec (sha2Core vp)).Domain :=
  .inl (.thash s k xs)

/-- A typed `H_msg` answer as bytes. -/
@[expose] def sha2HmsgVal (x : Sha2HmsgIn vp)
    (v : (hashSpec (sha2Core vp)).Range (sha2HmsgIdx vp x)) : Bytes vp.params.m := v

/-- A typed tweakable-hash answer as an answer of its role. -/
@[expose] def sha2ThashVal {s : Bytes vp.params.n} {k : Bytes 22} {xs : List (Bytes vp.params.n)}
    (u : (hashSpec (sha2Core vp)).Range (sha2ThashIdx vp s k xs)) :
    (sha2ExtSpec vp).Range (.inl (.thash s k xs)) := u

/-- A typed `PRF_msg` answer as an answer of the `PRF_msg` oracle. -/
@[expose] def sha2PrfVal {y : Sha2PrfIn vp} (u : (hashSpec (sha2Core vp)).Range (.inr y)) :
    (sha2ExtSpec vp).Range (.inr (.inr (.inr y))) := u

/-- A query of the typed oracles. -/
abbrev typedQuery (t : (hashSpec (sha2Core vp)).Domain) :
    OracleComp (unifSpec + hashSpec (sha2Core vp)) ((hashSpec (sha2Core vp)).Range t) :=
  query (spec := unifSpec + hashSpec (sha2Core vp)) (.inr t)

/-- A query of a private table of the oracles of the simulated world, drawn lazily. -/
@[expose] noncomputable def sha2PrivQuery (t : (sha2ExtSpec vp).Domain) :
    StateT (sha2ExtSpec vp).QueryCache (OracleComp (unifSpec + hashSpec (sha2Core vp)))
      ((sha2ExtSpec vp).Range t) :=
  StateT.mk fun pv => liftM (((sha2ExtSpec vp).randomOracle t).run pv)

/-- **The oracles of the simulated world over the typed oracles**: a tweakable-hash role is the
typed tweakable hash, the part of block `c < B` of the `H_msg` value at `x` is the part of the
typed `H_msg` value at `x`, `PRF_msg` is the typed `PRF_msg`; every other oracle is a private
table. -/
@[expose] noncomputable def sha2TypedExtImpl :
    QueryImpl (unifSpec + sha2ExtSpec vp)
      (StateT (sha2ExtSpec vp).QueryCache (OracleComp (unifSpec + hashSpec (sha2Core vp)))) where
  toFun
  | .inl n => liftM (query (spec := unifSpec + hashSpec (sha2Core vp)) (.inl n) :
      OracleComp (unifSpec + hashSpec (sha2Core vp)) (Fin (n + 1)))
  | .inr (.inl (.thash s k xs)) =>
      liftM (sha2ThashVal vp <$> typedQuery vp (sha2ThashIdx vp s k xs))
  | .inr (.inl (.hmsg r s rest)) => sha2PrivQuery vp (.inl (.hmsg r s rest))
  | .inr (.inl (.inner k o msg)) => sha2PrivQuery vp (.inl (.inner k o msg))
  | .inr (.inl (.outer k e)) => sha2PrivQuery vp (.inl (.outer k e))
  | .inr (.inl (.other x)) => sha2PrivQuery vp (.inl (.other x))
  | .inr (.inr (.inl i)) =>
      if i.2 < sha2MgfBlocks vp then
        liftM ((fun v => sha2HmsgPart vp i.2 (sha2HmsgVal vp i.1 v)) <$>
          typedQuery vp (sha2HmsgIdx vp i.1))
      else sha2PrivQuery vp (.inr (.inl i))
  | .inr (.inr (.inr (.inl i))) => sha2PrivQuery vp (.inr (.inr (.inl i)))
  | .inr (.inr (.inr (.inr y))) => liftM (sha2PrfVal vp <$> typedQuery vp (.inr y))

/-- The typed world passes a uniform draw through. -/
theorem sha2TypedExtImpl_apply_inl (n : ℕ) :
    sha2TypedExtImpl vp (.inl n) =
      liftM (query (spec := unifSpec + hashSpec (sha2Core vp)) (.inl n) :
        OracleComp (unifSpec + hashSpec (sha2Core vp)) (Fin (n + 1))) := rfl

/-- The cache of the oracles of the simulated world that a private table and a typed cache make
up. -/
@[expose] def sha2Merge
    (p : (sha2ExtSpec vp).QueryCache × (hashSpec (sha2Core vp)).QueryCache) :
    (sha2ExtSpec vp).QueryCache :=
  QueryCache.ofFn fun
  | .inl (.thash s k xs) => (p.2 (sha2ThashIdx vp s k xs)).map (sha2ThashVal vp)
  | .inl (.hmsg r s rest) => p.1 (.inl (.hmsg r s rest))
  | .inl (.inner k o msg) => p.1 (.inl (.inner k o msg))
  | .inl (.outer k e) => p.1 (.inl (.outer k e))
  | .inl (.other x) => p.1 (.inl (.other x))
  | .inr (.inl i) =>
      if i.2 < sha2MgfBlocks vp then
        (p.2 (sha2HmsgIdx vp i.1)).map fun v => sha2HmsgPart vp i.2 (sha2HmsgVal vp i.1 v)
      else p.1 (.inr (.inl i))
  | .inr (.inr (.inl i)) => p.1 (.inr (.inr (.inl i)))
  | .inr (.inr (.inr y)) => (p.2 (.inr y)).map (sha2PrfVal vp)

/-- The typed world on the oracles of the simulated world, with its private table and typed
cache. -/
@[expose] noncomputable def sha2TypedExtWorld :
    QueryImpl (unifSpec + sha2ExtSpec vp)
      (StateT ((sha2ExtSpec vp).QueryCache × (hashSpec (sha2Core vp)).QueryCache) ProbComp) :=
  ((hashSpec (sha2Core vp)).romImpl.mapStateTBase (sha2TypedExtImpl vp)).flattenStateT

/-- The queries of the oracles of the simulated world in which a query of the part of a block
`c < B` first queries the parts of all `B` blocks of its input. -/
@[expose] noncomputable def sha2TouchImpl :
    QueryImpl (unifSpec + sha2ExtSpec vp) (OracleComp (unifSpec + sha2ExtSpec vp)) where
  toFun
  | .inl n => query (spec := unifSpec + sha2ExtSpec vp) (.inl n)
  | .inr (.inl j) => query (spec := unifSpec + sha2ExtSpec vp) (.inr (.inl j))
  | .inr (.inr (.inl i)) =>
      if i.2 < sha2MgfBlocks vp then
        (List.range (sha2MgfBlocks vp)).mapM (fun c => Vector.toList <$> extBl vp (i.1, c)) >>=
          fun _ => extBl vp i
      else extBl vp i
  | .inr (.inr (.inr t)) => query (spec := unifSpec + sha2ExtSpec vp) (.inr (.inr (.inr t)))

/-- The touching oracle passes a uniform draw through. -/
theorem sha2TouchImpl_apply_inl (n : ℕ) :
    sha2TouchImpl vp (.inl n) = query (spec := unifSpec + sha2ExtSpec vp) (.inl n) := rfl

/-- The random oracle model of the oracles of the simulated world, with the parts of all blocks
of an input queried at once. -/
@[expose] noncomputable def sha2TouchWorld :
    QueryImpl (unifSpec + sha2ExtSpec vp) (StateT (sha2ExtSpec vp).QueryCache ProbComp) :=
  (sha2ExtSpec vp).romImpl ∘ₛ sha2TouchImpl vp

/-! ## A row of block parts drawn at once -/

/-- The cache with the parts of the blocks in `l` at input `x` set from the byte lists `ws`. -/
@[expose] def sha2FillL (x : Sha2HmsgIn vp) :
    List ℕ → List (List Byte) → (sha2ExtSpec vp).QueryCache → (sha2ExtSpec vp).QueryCache
  | c :: l, w :: ws, E => sha2FillL x l ws (E.cacheQuery (.inr (.inl (x, c))) (bytesOfList _ w))
  | _, _, E => E

/-- The cache with the parts of all blocks at input `x` set from the value `v`. -/
@[expose] def sha2FillRow (x : Sha2HmsgIn vp) (v : Bytes vp.params.m)
    (E : (sha2ExtSpec vp).QueryCache) : (sha2ExtSpec vp).QueryCache :=
  sha2FillL vp x (List.range (sha2MgfBlocks vp))
    ((List.range (sha2MgfBlocks vp)).map fun c => (sha2HmsgPart vp c v).toList) E

variable {vp}

/-- Filling leaves the entries outside the row alone. -/
theorem sha2FillL_apply_of_forall_ne {x : Sha2HmsgIn vp} {t : (sha2ExtSpec vp).Domain} :
    ∀ (l : List ℕ) (ws : List (List Byte)) (E : (sha2ExtSpec vp).QueryCache),
      (∀ c ∈ l, t ≠ .inr (.inl (x, c))) → sha2FillL vp x l ws E t = E t
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | c :: l, w :: ws, E, h => by
      rw [sha2FillL, sha2FillL_apply_of_forall_ne l ws _ fun c' hc' => h c' (by simp [hc']),
        QueryCache.cacheQuery_of_ne _ _ (h c (by simp))]

/-- Filling sets the entries of the row. -/
theorem sha2FillL_map_apply {x : Sha2HmsgIn vp} (f : (c : ℕ) → Bytes (sha2SliceLen vp c)) :
    ∀ (l : List ℕ) (E : (sha2ExtSpec vp).QueryCache), l.Nodup → ∀ c ∈ l,
      sha2FillL vp x l (l.map fun c => (f c).toList) E (.inr (.inl (x, c))) = some (f c)
  | [], _, _, _, hc => by simp at hc
  | c' :: l, E, hl, c, hc => by
      rw [List.nodup_cons] at hl
      rw [List.map_cons, sha2FillL, bytesOfList_toList]
      by_cases h : c = c'
      · subst h
        rw [sha2FillL_apply_of_forall_ne l _ _ fun c'' hc'' heq => hl.1 (by
          simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at heq
          exact heq ▸ hc''), QueryCache.cacheQuery_self]
      · exact sha2FillL_map_apply f l _ hl.2 c (by simpa [h] using hc)

/-- A uniform draw at an uncached point of a lazy random oracle. -/
theorem randomOracle_run_of_eq_none {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t, SampleableType (spec.Range t)] {t : ι} {E : spec.QueryCache} (h : E t = none) :
    (spec.randomOracle t).run E = ($ᵗ spec.Range t) >>= fun u => pure (u, E.cacheQuery t u) := by
  rw [randomOracle.run_eq, h]

/-- A read at a cached point of a lazy random oracle. -/
theorem randomOracle_run_of_eq_some {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t, SampleableType (spec.Range t)] {t : ι} {E : spec.QueryCache} {u : spec.Range t}
    (h : E t = some u) : (spec.randomOracle t).run E = pure (u, E) := by
  rw [randomOracle.run_eq, h]

/-- **Uncached parts drawn one by one**: querying the uncached parts of the blocks in `l` at an
input draws each uniformly and fills them in. -/
theorem run_simulateQ_romImpl_mapM_extBl {x : Sha2HmsgIn vp} : ∀ (l : List ℕ)
    (E : (sha2ExtSpec vp).QueryCache), l.Nodup → (∀ c ∈ l, E (.inr (.inl (x, c))) = none) →
    (simulateQ (sha2ExtSpec vp).romImpl
        (l.mapM fun c => Vector.toList <$> extBl vp (x, c))).run E =
      (fun ws => (ws, sha2FillL vp x l ws E)) <$>
        (l.mapM fun c => Vector.toList <$> ($ᵗ (Bytes (sha2SliceLen vp c)) :
          ProbComp (Bytes (sha2SliceLen vp c))))
  | [], E, _, _ => by simp [sha2FillL]
  | c :: l, E, hl, hE => by
      rw [List.nodup_cons] at hl
      have hq : simulateQ (sha2ExtSpec vp).romImpl (extBl vp (x, c)) =
          (sha2ExtSpec vp).randomOracle (.inr (.inl (x, c))) :=
        simulateQ_romImpl_roQuery (spec := sha2ExtSpec vp) _
      simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, hq,
        StateT.run_bind, randomOracle_run_of_eq_none (hE c (by simp)),
        bind_assoc, pure_bind, map_bind, bind_map_left]
      refine bind_congr fun u => ?_
      rw [run_simulateQ_romImpl_mapM_extBl l _ hl.2 fun c' hc' => by
        rw [QueryCache.cacheQuery_of_ne _ _ (by
          simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
          exact fun h => hl.1 (h ▸ hc'))]
        exact hE c' (by simp [hc'])]
      simp only [StateT.run_pure, map_pure, sha2FillL, bytesOfList_toList, bind_map_left]

/-- **A row of uncached parts drawn at once**: querying the parts of all blocks at an input whose
parts are all uncached draws a uniform `H_msg` value and fills in its parts. -/
theorem run_simulateQ_romImpl_mapM_extBl_range {x : Sha2HmsgIn vp}
    {E : (sha2ExtSpec vp).QueryCache}
    (hE : ∀ c < sha2MgfBlocks vp, E (.inr (.inl (x, c))) = none) :
    (simulateQ (sha2ExtSpec vp).romImpl ((List.range (sha2MgfBlocks vp)).mapM fun c =>
        Vector.toList <$> extBl vp (x, c))).run E =ᵈ
      (fun v : Bytes vp.params.m =>
        ((List.range (sha2MgfBlocks vp)).map fun c => (sha2HmsgPart vp c v).toList,
          sha2FillRow vp x v E)) <$> ($ᵗ (Bytes vp.params.m) : ProbComp (Bytes vp.params.m)) := by
  rw [run_simulateQ_romImpl_mapM_extBl _ E List.nodup_range fun c hc => hE c
    (List.mem_range.1 hc)]
  have hm : ((List.range (sha2MgfBlocks vp)).mapM fun c =>
      Vector.toList <$> ($ᵗ (Bytes (sha2SliceLen vp c)) : ProbComp (Bytes (sha2SliceLen vp c)))) =
      (sha2BlkLens vp).mapM fun l => Vector.toList <$> ($ᵗ (Bytes l) : ProbComp (Bytes l)) := by
    rw [sha2BlkLens, List.mapM_map]
    rfl
  rw [hm]
  refine ((evalDistEq_list_mapM_uniformSample_bytes _ _ sum_sha2BlkLens).map _).trans ?_
  rw [Functor.map_map]
  simp only [chopList_sha2BlkLens, sha2FillRow]
  exact EvalDistEq.refl _

/-- **Cached parts read back**: querying parts of blocks that are all cached returns them and
leaves the cache unchanged. -/
theorem run_simulateQ_romImpl_mapM_extBl_of_cached {x : Sha2HmsgIn vp}
    {E : (sha2ExtSpec vp).QueryCache} (f : (c : ℕ) → Bytes (sha2SliceLen vp c)) :
    ∀ l : List ℕ, (∀ c ∈ l, E (.inr (.inl (x, c))) = some (f c)) →
      (simulateQ (sha2ExtSpec vp).romImpl (l.mapM fun c =>
        Vector.toList <$> extBl vp (x, c))).run E = pure (l.map fun c => (f c).toList, E)
  | [], _ => by simp
  | c :: l, hE => by
      have hq : simulateQ (sha2ExtSpec vp).romImpl (extBl vp (x, c)) =
          (sha2ExtSpec vp).randomOracle (.inr (.inl (x, c))) :=
        simulateQ_romImpl_roQuery (spec := sha2ExtSpec vp) _
      simp only [List.mapM_cons, simulateQ_bind, simulateQ_map, simulateQ_pure, hq,
        StateT.run_bind, StateT.run_map, randomOracle_run_of_eq_some (hE c (by simp)),
        map_pure, pure_bind,
        run_simulateQ_romImpl_mapM_extBl_of_cached f l fun c' hc' => hE c' (by simp [hc']),
        StateT.run_pure, List.map_cons]

/-! ## The merged cache -/

@[simp] theorem sha2ThashIdx_inj {s s' : Bytes vp.params.n} {k k' : Bytes 22}
    {xs xs' : List (Bytes vp.params.n)} :
    sha2ThashIdx vp s k xs = sha2ThashIdx vp s' k' xs' ↔ s = s' ∧ k = k' ∧ xs = xs' := by
  constructor
  · intro h
    simp only [sha2ThashIdx, Sum.inl.injEq] at h
    injection h with h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

@[simp] theorem sha2HmsgIdx_inj {x x' : Sha2HmsgIn vp} :
    sha2HmsgIdx vp x = sha2HmsgIdx vp x' ↔ x = x' := by
  constructor
  · intro h
    obtain ⟨a, b, c, d⟩ := x
    obtain ⟨a', b', c', d'⟩ := x'
    simp only [sha2HmsgIdx, Sum.inl.injEq] at h
    injection h with h₁ h₂ h₃ h₄
    subst h₁ h₂ h₃ h₄
    rfl
  · rintro rfl
    rfl

@[simp] theorem sha2ThashIdx_ne_sha2HmsgIdx {s : Bytes vp.params.n} {k : Bytes 22}
    {xs : List (Bytes vp.params.n)} {x : Sha2HmsgIn vp} :
    sha2ThashIdx vp s k xs ≠ sha2HmsgIdx vp x := by
  simp [sha2ThashIdx, sha2HmsgIdx]

@[simp] theorem sha2HmsgIdx_ne_sha2ThashIdx {s : Bytes vp.params.n} {k : Bytes 22}
    {xs : List (Bytes vp.params.n)} {x : Sha2HmsgIn vp} :
    sha2HmsgIdx vp x ≠ sha2ThashIdx vp s k xs := by
  simp [sha2ThashIdx, sha2HmsgIdx]

@[simp] theorem sha2ThashIdx_ne_inr {s : Bytes vp.params.n} {k : Bytes 22}
    {xs : List (Bytes vp.params.n)} {y : Sha2PrfIn vp} :
    sha2ThashIdx vp s k xs ≠ .inr y := by
  simp [sha2ThashIdx]

@[simp] theorem sha2HmsgIdx_ne_inr {x : Sha2HmsgIn vp} {y : Sha2PrfIn vp} :
    sha2HmsgIdx vp x ≠ .inr y := by
  simp [sha2HmsgIdx]

@[simp] theorem inr_ne_sha2ThashIdx {s : Bytes vp.params.n} {k : Bytes 22}
    {xs : List (Bytes vp.params.n)} {y : Sha2PrfIn vp} :
    (.inr y : (hashSpec (sha2Core vp)).Domain) ≠ sha2ThashIdx vp s k xs := by
  simp [sha2ThashIdx]

@[simp] theorem inr_ne_sha2HmsgIdx {x : Sha2HmsgIn vp} {y : Sha2PrfIn vp} :
    (.inr y : (hashSpec (sha2Core vp)).Domain) ≠ sha2HmsgIdx vp x := by
  simp [sha2HmsgIdx]

/-- The merged cache reads the private table at a point only through its entry there. -/
theorem sha2Merge_fst_congr {pv₁ pv₂ : (sha2ExtSpec vp).QueryCache}
    {c : (hashSpec (sha2Core vp)).QueryCache} {t : (sha2ExtSpec vp).Domain}
    (h : pv₁ t = pv₂ t) :
    sha2Merge vp (pv₁, c) t = sha2Merge vp (pv₂, c) t := by
  rcases t with ((_ | _ | _ | _ | _) | i | i | y) <;> simp_all [sha2Merge]

/-- An answer stored in the private table at a point the merged cache reads from it. -/
theorem sha2Merge_cacheQuery_priv {pv : (sha2ExtSpec vp).QueryCache}
    {c : (hashSpec (sha2Core vp)).QueryCache} {t : (sha2ExtSpec vp).Domain}
    (ht : ∀ pv' : (sha2ExtSpec vp).QueryCache, sha2Merge vp (pv', c) t = pv' t)
    (u : (sha2ExtSpec vp).Range t) :
    sha2Merge vp (pv.cacheQuery t u, c) = (sha2Merge vp (pv, c)).cacheQuery t u := by
  refine QueryCache.ext fun t' => ?_
  by_cases heq : t' = t
  · subst heq
    rw [ht, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ heq]
    exact sha2Merge_fst_congr (QueryCache.cacheQuery_of_ne _ _ heq)

/-- An answer stored at a typed tweakable hash is stored at its role. -/
theorem sha2Merge_cacheQuery_thash {pv : (sha2ExtSpec vp).QueryCache}
    {c : (hashSpec (sha2Core vp)).QueryCache} (s : Bytes vp.params.n) (k : Bytes 22)
    (xs : List (Bytes vp.params.n))
    (u : (hashSpec (sha2Core vp)).Range (sha2ThashIdx vp s k xs)) :
    sha2Merge vp (pv, c.cacheQuery (sha2ThashIdx vp s k xs) u) =
      (sha2Merge vp (pv, c)).cacheQuery (.inl (.thash s k xs)) (sha2ThashVal vp u) := by
  refine QueryCache.ext fun t' => ?_
  by_cases heq : t' = .inl (.thash s k xs)
  · subst heq
    simp [sha2Merge]
  · rw [QueryCache.cacheQuery_of_ne _ _ heq]
    rcases t' with ((⟨s', k', xs'⟩ | _ | _ | _ | _) | i | i | y) <;>
      simp_all [sha2Merge, QueryCache.cacheQuery_of_ne]

/-- An answer stored at a typed `PRF_msg` is stored at the `PRF_msg` oracle. -/
theorem sha2Merge_cacheQuery_prf {pv : (sha2ExtSpec vp).QueryCache}
    {c : (hashSpec (sha2Core vp)).QueryCache} (y : Sha2PrfIn vp)
    (u : (hashSpec (sha2Core vp)).Range (.inr y)) :
    sha2Merge vp (pv, c.cacheQuery (.inr y) u) =
      (sha2Merge vp (pv, c)).cacheQuery (.inr (.inr (.inr y))) (sha2PrfVal vp u) := by
  refine QueryCache.ext fun t' => ?_
  by_cases heq : t' = .inr (.inr (.inr y))
  · subst heq
    simp [sha2Merge]
  · rw [QueryCache.cacheQuery_of_ne _ _ heq]
    rcases t' with ((_ | _ | _ | _ | _) | i | i | y') <;>
      simp_all [sha2Merge, QueryCache.cacheQuery_of_ne]

/-- An answer stored at a typed `H_msg` fills the parts of its blocks. -/
theorem sha2Merge_cacheQuery_hmsg {pv : (sha2ExtSpec vp).QueryCache}
    {c : (hashSpec (sha2Core vp)).QueryCache} (x : Sha2HmsgIn vp)
    (v : (hashSpec (sha2Core vp)).Range (sha2HmsgIdx vp x)) :
    sha2Merge vp (pv, c.cacheQuery (sha2HmsgIdx vp x) v) =
      sha2FillRow vp x (sha2HmsgVal vp x v) (sha2Merge vp (pv, c)) := by
  refine QueryCache.ext fun t' => ?_
  rcases t' with ((⟨s', k', xs'⟩ | _ | _ | _ | _) | ⟨x', c'⟩ | i | y)
  case inr.inl =>
    by_cases hc : c' < sha2MgfBlocks vp
    · by_cases hx : x' = x
      · subst hx
        rw [sha2FillRow, sha2FillL_map_apply _ _ _ List.nodup_range c' (List.mem_range.2 hc)]
        simp [sha2Merge, hc]
      · rw [sha2FillRow, sha2FillL_apply_of_forall_ne _ _ _ fun c'' _ h => hx (by
          simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
          exact h.1)]
        have : sha2HmsgIdx vp x' ≠ sha2HmsgIdx vp x := fun h => hx (by
          obtain ⟨a, b, c, d⟩ := x; obtain ⟨a', b', c', d'⟩ := x'
          simp only [sha2HmsgIdx, Sum.inl.injEq] at h
          injection h with h₁ h₂ h₃ h₄
          subst h₁ h₂ h₃ h₄
          rfl)
        simp [sha2Merge, hc, QueryCache.cacheQuery_of_ne _ _ this]
    · rw [sha2FillRow, sha2FillL_apply_of_forall_ne _ _ _ fun c'' hc'' h => hc (by
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
        exact h.2 ▸ List.mem_range.1 hc'')]
      simp [sha2Merge, hc]
  all_goals
    rw [sha2FillRow, sha2FillL_apply_of_forall_ne _ _ _ fun _ _ h => by simp at h]
    simp [sha2Merge, QueryCache.cacheQuery_of_ne]

/-! ## The typed world on the oracles of the simulated world -/

/-- A query of a private table at a point the merged cache reads from it. -/
theorem map_randomOracle_run_sha2Merge_priv {pv : (sha2ExtSpec vp).QueryCache}
    {c : (hashSpec (sha2Core vp)).QueryCache} {t : (sha2ExtSpec vp).Domain}
    (ht : ∀ pv' : (sha2ExtSpec vp).QueryCache, sha2Merge vp (pv', c) t = pv' t) :
    (fun z => (z.1, sha2Merge vp (z.2, c))) <$> ((sha2ExtSpec vp).randomOracle t).run pv =
      ((sha2ExtSpec vp).randomOracle t).run (sha2Merge vp (pv, c)) := by
  rw [randomOracle.run_eq, randomOracle.run_eq, ht]
  cases pv t with
  | some u => simp
  | none => simp [sha2Merge_cacheQuery_priv ht]

/-- The typed world's step at a query, through its handler on the typed cache. -/
theorem sha2TypedExtWorld_run (t : (unifSpec + sha2ExtSpec vp).Domain)
    (pv : (sha2ExtSpec vp).QueryCache) (c : (hashSpec (sha2Core vp)).QueryCache) :
    (sha2TypedExtWorld vp t).run (pv, c) =
      (fun y => (y.1.1, (y.1.2, y.2))) <$>
        (simulateQ (hashSpec (sha2Core vp)).romImpl ((sha2TypedExtImpl vp t).run pv)).run c :=
  rfl

/-- A private query in the typed world. -/
theorem run_simulateQ_romImpl_sha2PrivQuery (t : (sha2ExtSpec vp).Domain)
    (pv : (sha2ExtSpec vp).QueryCache) (c : (hashSpec (sha2Core vp)).QueryCache) :
    (simulateQ (hashSpec (sha2Core vp)).romImpl ((sha2PrivQuery vp t).run pv)).run c =
      (fun z => (z, c)) <$> ((sha2ExtSpec vp).randomOracle t).run pv := by
  simp only [sha2PrivQuery, StateT.run_mk]
  exact simulateQ_romImpl_liftM_run _ c

/-- A typed query, lifted to the private table, in the typed world. -/
theorem run_simulateQ_romImpl_liftM_typed {α : Type}
    (oa : OracleComp (unifSpec + hashSpec (sha2Core vp)) α) (pv : (sha2ExtSpec vp).QueryCache)
    (c : (hashSpec (sha2Core vp)).QueryCache) :
    (simulateQ (hashSpec (sha2Core vp)).romImpl
        ((liftM oa : StateT (sha2ExtSpec vp).QueryCache
          (OracleComp (unifSpec + hashSpec (sha2Core vp))) α).run pv)).run c =
      (fun z => ((z.1, pv), z.2)) <$> (simulateQ (hashSpec (sha2Core vp)).romImpl oa).run c := by
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp]
  rfl

/-- The touched queries of a private point. -/
theorem sha2TouchWorld_run_priv (t : (sha2ExtSpec vp).Domain)
    (ht : sha2TouchImpl vp (.inr t) = query (spec := unifSpec + sha2ExtSpec vp) (.inr t))
    (E : (sha2ExtSpec vp).QueryCache) :
    (sha2TouchWorld vp (.inr t)).run E = ((sha2ExtSpec vp).randomOracle t).run E := by
  rw [sha2TouchWorld, QueryImpl.apply_compose, ht]
  exact congrArg (StateT.run · E) (simulateQ_romImpl_roQuery (spec := sha2ExtSpec vp) t)

/-- A private query: the typed world and the touched world agree through the merged cache. -/
theorem map_sha2TypedExtWorld_run_priv {t : (sha2ExtSpec vp).Domain}
    (hq : sha2TypedExtImpl vp (.inr t) = sha2PrivQuery vp t)
    (ht : sha2TouchImpl vp (.inr t) = query (spec := unifSpec + sha2ExtSpec vp) (.inr t))
    (pv : (sha2ExtSpec vp).QueryCache) (c : (hashSpec (sha2Core vp)).QueryCache)
    (hm : ∀ pv' : (sha2ExtSpec vp).QueryCache, sha2Merge vp (pv', c) t = pv' t) :
    Prod.map id (sha2Merge vp) <$> (sha2TypedExtWorld vp (.inr t)).run (pv, c) =
      (sha2TouchWorld vp (.inr t)).run (sha2Merge vp (pv, c)) := by
  rw [sha2TypedExtWorld_run, hq, run_simulateQ_romImpl_sha2PrivQuery,
    sha2TouchWorld_run_priv t ht,
    ← map_randomOracle_run_sha2Merge_priv hm, Functor.map_map, Functor.map_map]
  rfl

/-- A tweakable-hash role: the typed world and the touched world agree through the merged
cache. -/
theorem map_sha2TypedExtWorld_run_thash (s : Bytes vp.params.n) (k : Bytes 22)
    (xs : List (Bytes vp.params.n)) (pv : (sha2ExtSpec vp).QueryCache)
    (c : (hashSpec (sha2Core vp)).QueryCache) :
    Prod.map id (sha2Merge vp) <$>
        (sha2TypedExtWorld vp (.inr (.inl (.thash s k xs)))).run (pv, c) =
      (sha2TouchWorld vp (.inr (.inl (.thash s k xs)))).run (sha2Merge vp (pv, c)) := by
  rw [sha2TypedExtWorld_run, sha2TouchWorld_run_priv _ rfl]
  change _ <$> (_ <$> (simulateQ (hashSpec (sha2Core vp)).romImpl ((liftM (sha2ThashVal vp <$>
    typedQuery vp (sha2ThashIdx vp s k xs)) : StateT (sha2ExtSpec vp).QueryCache
      (OracleComp (unifSpec + hashSpec (sha2Core vp))) _).run pv)).run c) = _
  rw [run_simulateQ_romImpl_liftM_typed, simulateQ_map, StateT.run_map,
    simulateQ_romImpl_roQuery (spec := hashSpec (sha2Core vp)), randomOracle.run_eq,
    randomOracle.run_eq]
  have hm : sha2Merge vp (pv, c) (.inl (.thash s k xs)) =
      (c (sha2ThashIdx vp s k xs)).map (sha2ThashVal vp) := rfl
  rw [hm]
  cases c (sha2ThashIdx vp s k xs) with
  | some u => simp
  | none =>
      simp only [Option.map_none, map_bind, map_pure, Prod.map_apply, id,
        sha2Merge_cacheQuery_thash]
      rfl

/-- `PRF_msg`: the typed world and the touched world agree through the merged cache. -/
theorem map_sha2TypedExtWorld_run_prf (y : Sha2PrfIn vp) (pv : (sha2ExtSpec vp).QueryCache)
    (c : (hashSpec (sha2Core vp)).QueryCache) :
    Prod.map id (sha2Merge vp) <$>
        (sha2TypedExtWorld vp (.inr (.inr (.inr (.inr y))))).run (pv, c) =
      (sha2TouchWorld vp (.inr (.inr (.inr (.inr y))))).run (sha2Merge vp (pv, c)) := by
  rw [sha2TypedExtWorld_run, sha2TouchWorld_run_priv _ rfl]
  change _ <$> (_ <$> (simulateQ (hashSpec (sha2Core vp)).romImpl ((liftM (sha2PrfVal vp <$>
    typedQuery vp (.inr y)) : StateT (sha2ExtSpec vp).QueryCache
      (OracleComp (unifSpec + hashSpec (sha2Core vp))) _).run pv)).run c) = _
  rw [run_simulateQ_romImpl_liftM_typed, simulateQ_map, StateT.run_map,
    simulateQ_romImpl_roQuery (spec := hashSpec (sha2Core vp)), randomOracle.run_eq,
    randomOracle.run_eq]
  have hm : sha2Merge vp (pv, c) (.inr (.inr (.inr y))) = (c (.inr y)).map (sha2PrfVal vp) := rfl
  rw [hm]
  cases c (.inr y) with
  | some u => simp
  | none =>
      simp only [Option.map_none, map_bind, map_pure, Prod.map_apply, id, sha2Merge_cacheQuery_prf]
      rfl

/-- A uniform draw: the typed world and the touched world agree through the merged cache. -/
theorem map_sha2TypedExtWorld_run_unif (n : ℕ) (pv : (sha2ExtSpec vp).QueryCache)
    (c : (hashSpec (sha2Core vp)).QueryCache) :
    Prod.map id (sha2Merge vp) <$> (sha2TypedExtWorld vp (.inl n)).run (pv, c) =
      (sha2TouchWorld vp (.inl n)).run (sha2Merge vp (pv, c)) := by
  rw [sha2TypedExtWorld_run]
  change _ <$> (_ <$> (simulateQ (hashSpec (sha2Core vp)).romImpl ((liftM
    (query (spec := unifSpec + hashSpec (sha2Core vp)) (.inl n) :
      OracleComp (unifSpec + hashSpec (sha2Core vp)) (Fin (n + 1))) :
        StateT (sha2ExtSpec vp).QueryCache (OracleComp (unifSpec + hashSpec (sha2Core vp)))
          _).run pv)).run c) = _
  rw [run_simulateQ_romImpl_liftM_typed, sha2TouchWorld, QueryImpl.apply_compose]
  simp [sha2TouchImpl, Functor.map_map, unifFwdImpl, QueryImpl.liftTarget]

/-- The part of a block `c < B`: the typed world and the touched world agree in law through the
merged cache. -/
theorem map_sha2TypedExtWorld_run_blk (x : Sha2HmsgIn vp) (c' : ℕ) (hc : c' < sha2MgfBlocks vp)
    (pv : (sha2ExtSpec vp).QueryCache) (c : (hashSpec (sha2Core vp)).QueryCache) :
    Prod.map id (sha2Merge vp) <$> (sha2TypedExtWorld vp (.inr (.inr (.inl (x, c'))))).run (pv, c)
      =ᵈ (sha2TouchWorld vp (.inr (.inr (.inl (x, c'))))).run (sha2Merge vp (pv, c)) := by
  have hL : (sha2TypedExtWorld vp (.inr (.inr (.inl (x, c'))))).run (pv, c) =
      (fun z => (sha2HmsgPart vp c' (sha2HmsgVal vp x z.1), (pv, z.2))) <$>
        ((hashSpec (sha2Core vp)).randomOracle (sha2HmsgIdx vp x)).run c := by
    rw [sha2TypedExtWorld_run]
    change _ <$> (simulateQ (hashSpec (sha2Core vp)).romImpl ((if c' < sha2MgfBlocks vp then
      liftM ((fun v => sha2HmsgPart vp c' (sha2HmsgVal vp x v)) <$>
        typedQuery vp (sha2HmsgIdx vp x)) else sha2PrivQuery vp (.inr (.inl (x, c')))).run pv)).run
          c = _
    simp only [hc, ↓reduceIte]
    rw [run_simulateQ_romImpl_liftM_typed, simulateQ_map, StateT.run_map,
      simulateQ_romImpl_roQuery (spec := hashSpec (sha2Core vp)), Functor.map_map,
      Functor.map_map]
  have hR : ∀ E, (sha2TouchWorld vp (.inr (.inr (.inl (x, c'))))).run E =
      (simulateQ (sha2ExtSpec vp).romImpl ((List.range (sha2MgfBlocks vp)).mapM fun c =>
        Vector.toList <$> extBl vp (x, c))).run E >>= fun z =>
          ((sha2ExtSpec vp).randomOracle (.inr (.inl (x, c')))).run z.2 := fun E => by
    rw [sha2TouchWorld, QueryImpl.apply_compose]
    change (simulateQ (sha2ExtSpec vp).romImpl (if c' < sha2MgfBlocks vp then _ else _)).run E = _
    simp only [hc, ↓reduceIte]
    rw [simulateQ_bind, StateT.run_bind]
    refine bind_congr fun z => ?_
    exact congrArg (StateT.run · z.2) (simulateQ_romImpl_roQuery (spec := sha2ExtSpec vp) _)
  rw [hL, hR, randomOracle.run_eq]
  cases h : c (sha2HmsgIdx vp x) with
  | some v =>
      have hE : ∀ c'' ∈ List.range (sha2MgfBlocks vp),
          sha2Merge vp (pv, c) (.inr (.inl (x, c''))) =
          some (sha2HmsgPart vp c'' (sha2HmsgVal vp x v)) := fun c'' hc'' => by
        simp [sha2Merge, List.mem_range.1 hc'', h]
      rw [run_simulateQ_romImpl_mapM_extBl_of_cached _ _ hE, pure_bind,
        randomOracle_run_of_eq_some (hE c' (List.mem_range.2 hc))]
      simp only [map_pure, Prod.map_apply, id]
      exact EvalDistEq.rfl
  | none =>
      have hE : ∀ c'' < sha2MgfBlocks vp, sha2Merge vp (pv, c) (.inr (.inl (x, c''))) = none :=
        fun c'' hc'' => by simp [sha2Merge, hc'', h]
      refine EvalDistEq.trans ?_ ((run_simulateQ_romImpl_mapM_extBl_range hE).bind_left _).symm
      simp only [map_bind, map_pure, Prod.map_apply, id, sha2Merge_cacheQuery_hmsg, bind_map_left]
      have hF : ∀ v : Bytes vp.params.m,
          ((sha2ExtSpec vp).randomOracle (.inr (.inl (x, c')))).run
            (sha2FillRow vp x v (sha2Merge vp (pv, c))) =
          pure (sha2HmsgPart vp c' v, sha2FillRow vp x v (sha2Merge vp (pv, c))) := fun v =>
        randomOracle_run_of_eq_some (sha2FillL_map_apply (fun c => sha2HmsgPart vp c v) _ _
          List.nodup_range c' (List.mem_range.2 hc))
      simp only [hF]
      exact EvalDistEq.rfl

/-- **The typed world agrees in law with the touched world at every query**, through the merged
cache. -/
theorem map_sha2TypedExtWorld_run_evalDistEq (t : (unifSpec + sha2ExtSpec vp).Domain)
    (p : (sha2ExtSpec vp).QueryCache × (hashSpec (sha2Core vp)).QueryCache) :
    Prod.map id (sha2Merge vp) <$> (sha2TypedExtWorld vp t).run p =ᵈ
      (sha2TouchWorld vp t).run (sha2Merge vp p) := by
  obtain ⟨pv, c⟩ := p
  rcases t with
    n | ((⟨s, k, xs⟩ | ⟨r, s, rest⟩ | ⟨k, o, msg⟩ | ⟨k, e⟩ | x) | ⟨x, c'⟩ | i | y)
  · rw [map_sha2TypedExtWorld_run_unif]
  · rw [map_sha2TypedExtWorld_run_thash]
  · rw [map_sha2TypedExtWorld_run_priv rfl rfl pv c fun _ => rfl]
  · rw [map_sha2TypedExtWorld_run_priv rfl rfl pv c fun _ => rfl]
  · rw [map_sha2TypedExtWorld_run_priv rfl rfl pv c fun _ => rfl]
  · rw [map_sha2TypedExtWorld_run_priv rfl rfl pv c fun _ => rfl]
  · by_cases hc : c' < sha2MgfBlocks vp
    · exact map_sha2TypedExtWorld_run_blk x c' hc pv c
    · have hq : sha2TypedExtImpl vp (.inr (.inr (.inl (x, c')))) =
          sha2PrivQuery vp (.inr (.inl (x, c'))) := by
        change (if c' < sha2MgfBlocks vp then _ else _) = _
        simp only [hc, ↓reduceIte]
      have ht : sha2TouchImpl vp (.inr (.inr (.inl (x, c')))) =
          query (spec := unifSpec + sha2ExtSpec vp) (.inr (.inr (.inl (x, c')))) := by
        change (if c' < sha2MgfBlocks vp then _ else _) = _
        simp only [hc, ↓reduceIte]
        rfl
      rw [map_sha2TypedExtWorld_run_priv hq ht pv c fun _ => by simp [sha2Merge, hc]]
  · rw [map_sha2TypedExtWorld_run_priv rfl rfl pv c fun _ => rfl]
  · rw [map_sha2TypedExtWorld_run_prf]

/-- **The typed world is the touched world in law**, through the merged cache, on every program
over the oracles of the simulated world. -/
theorem map_run_simulateQ_sha2TypedExtWorld {α : Type}
    (X : OracleComp (unifSpec + sha2ExtSpec vp) α)
    (p : (sha2ExtSpec vp).QueryCache × (hashSpec (sha2Core vp)).QueryCache) :
    Prod.map id (sha2Merge vp) <$> (simulateQ (sha2TypedExtWorld vp) X).run p =ᵈ
      (simulateQ (sha2TouchWorld vp) X).run (sha2Merge vp p) :=
  evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq _ _ _
    map_sha2TypedExtWorld_run_evalDistEq X p

/-- A touched query is the query after some discarded queries. -/
theorem exists_sha2TouchImpl_eq_bind (t : (unifSpec + sha2ExtSpec vp).Domain) :
    ∃ pre : OracleComp (unifSpec + sha2ExtSpec vp) Unit,
      sha2TouchImpl vp t = pre >>= fun _ => query (spec := unifSpec + sha2ExtSpec vp) t := by
  rcases t with n | j | ⟨x, c'⟩ | t
  · exact ⟨pure (), by rw [pure_bind]; rfl⟩
  · exact ⟨pure (), by rw [pure_bind]; rfl⟩
  · refine ⟨if c' < sha2MgfBlocks vp then
      (List.range (sha2MgfBlocks vp)).mapM (fun c => Vector.toList <$> extBl vp (x, c)) >>=
        fun _ => pure () else pure (), ?_⟩
    change (if c' < sha2MgfBlocks vp then _ else _) = _
    split_ifs
    · rw [bind_assoc]
      simp only [pure_bind]
      rfl
    · rw [pure_bind]
      rfl
  · exact ⟨pure (), by rw [pure_bind]; rfl⟩

/-- **The touched world has the results of the random oracle model in law**: the queries it adds
are discarded. -/
theorem fst_map_run_simulateQ_sha2TouchWorld {α : Type}
    (X : OracleComp (unifSpec + sha2ExtSpec vp) α) (E : (sha2ExtSpec vp).QueryCache) :
    Prod.fst <$> (simulateQ (sha2TouchWorld vp) X).run E =ᵈ
      Prod.fst <$> (simulateQ (sha2ExtSpec vp).romImpl X).run E := by
  rw [sha2TouchWorld, QueryImpl.simulateQ_compose]
  induction X using OracleComp.inductionOn generalizing E with
  | pure a => exact EvalDistEq.rfl
  | query_bind t k ih =>
    obtain ⟨pre, hpre⟩ := exists_sha2TouchImpl_eq_bind (vp := vp) t
    rw [simulateQ_bind, simulateQ_spec_query, hpre, bind_assoc]
    refine (fst_map_run_simulateQ_romImpl_bind_discard pre _ E).trans ?_
    simp only [simulateQ_bind, StateT.run_bind, map_bind]
    exact EvalDistEq.bind_right _ fun z => ih z.1 z.2

end SLHDSA.Security
