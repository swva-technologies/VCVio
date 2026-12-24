/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import HashSig.SLHDSA.Security.Sha2Budget

/-!
# Query counts of SLH-DSA in the random oracle model

Key generation of `romScheme` makes only uniform draws and tweakable-hash queries; signing makes
one `PRF_msg` query, one `H_msg` query and tweakable-hash queries; verification makes one `H_msg`
query and tweakable-hash queries. So for every predicate on queries that holds at no uniform draw
and at no tweakable-hash query, key generation makes none of its queries, and signing and
verification make one for each of their `H_msg` and `PRF_msg` queries at which it holds.

## Main statements

* `isQueryBoundP_romScheme_keygen`, `isQueryBoundP_romScheme_sign`,
  `isQueryBoundP_romScheme_verify`: the query counts of the scheme.
* `isQueryBoundP_sha2CommonExperiment_hmsg`, `isQueryBoundP_sha2CommonExperiment_prf`,
  `isQueryBoundP_sha2CommonExperiment_role`: the experiment on the common interface makes
  `qs + 1` typed `H_msg` queries, `qs` typed `PRF_msg` queries and `qh` role queries.
* `isQueryBoundP_simulateQ_sha2SubCommonImpl_h`, `isQueryBoundP_simulateQ_sha2SubCommonImpl_p`,
  `isQueryBoundP_simulateQ_sha2SubCommonImpl_r`: on the split interface, `B + 1` digest and block
  queries per typed `H_msg` query, two HMAC steps per typed `PRF_msg` query, one role query per
  role query.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.Security

variable {vp : ValidatedParams} {core : CorePrimitives vp.params}

section Counts

variable {p : (unifSpec + hashSpec core).Domain → Prop} [DecidablePred p]
  (hu : ∀ n, ¬p (.inl n)) (ht : ∀ s k xs, ¬p (.inr (.inl (.thash s k xs))))

include ht in
/-- A tweakable-hash query is no `p`-query. -/
private theorem isQueryBoundP_tl_zero (s : core.PkSeed) (a : Adrs) (xs : List core.Y) :
    IsQueryBoundP (PublicHash.tl core s a xs : OracleComp (unifSpec + hashSpec core) core.Y) p 0 :=
  (isQueryBoundP_query_iff _ _ _).2 fun h => absurd h (ht _ _ _)

include hu in
/-- A probabilistic computation makes no `p`-query. -/
private theorem isQueryBoundP_liftM_zero {α : Type} (oa : ProbComp α) :
    IsQueryBoundP (liftM oa : OracleComp (unifSpec + hashSpec core) α) p 0 :=
  (isQueryBoundP_liftM_isRight oa).of_imp fun t h => by
    rcases t with n | t
    exacts [(hu n h).elim, rfl]

include hu ht in
/-- **Key generation makes no `p`-query.** -/
theorem isQueryBoundP_romScheme_keygen (e : core.SkSeed ≃ core.Y)
    (optRand : PublicKeyCore core → ProbComp core.Y) (pkSeedDist : ProbComp core.PkSeed)
    [SampleableType core.SkSeed] [SampleableType core.SkPrf] [DecidableEq core.Y] :
    IsQueryBoundP (romScheme core e optRand pkSeedDist).keygen p 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_zero hu _) fun pkSeed =>
    isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_zero hu _) fun _ =>
      isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_zero hu _) fun _ =>
        isQueryBoundP_bind_zero _ _ (GeneralScheme.keygenInternalWithSecretM_pred
          (IsQueryBoundP · p 0) (isQueryBoundP_pure _ · 0) isQueryBoundP_bind_zero core
          (fun a _ => isQueryBoundP_tl_zero ht pkSeed a _) pkSeed
          fun a _ => isQueryBoundP_tl_zero ht pkSeed a) fun _ => isQueryBoundP_pure _ _ _

include ht in
/-- Signing at a randomizer makes `p`-queries only at its `H_msg` query. -/
theorem isQueryBoundP_signInternalWithSecretRandomizerM (e : core.SkSeed ≃ core.Y)
    (skSeed : core.SkSeed) (msg : List Byte) (pkSeed : core.PkSeed) (pkRoot R : core.Y) {n : ℕ}
    (hn : p (.inr (.inl (.hmsg R pkSeed pkRoot msg))) → 0 < n) :
    IsQueryBoundP (GeneralScheme.signInternalWithSecretRandomizerM core
      (oracleSecret core e pkSeed skSeed) msg pkSeed pkRoot R :
        OracleComp (unifSpec + hashSpec core) _) p n :=
  have htl := isQueryBoundP_tl_zero ht pkSeed
  have hs : ∀ a : Adrs, a.IsSecretKey →
      IsQueryBoundP (oracleSecret core e pkSeed skSeed a :
        OracleComp (unifSpec + hashSpec core) core.Y) p 0 := fun a _ => htl a _
  have hf := fun a (_ : a.type ≤ 4) x => htl a [x]
  have hh := fun a (_ : a.type ≤ 4) l r => htl a [l, r]
  have htl := fun a (_ : a.type ≤ 4) => htl a
  isQueryBoundP_bind (n := n) (m := 0) ((isQueryBoundP_query_iff _ _ _).2 hn) fun _ _ =>
    isQueryBoundP_bind_zero _ _ (forsSignWithSecret_pred (IsQueryBoundP · _ 0)
      (isQueryBoundP_pure _ · 0) isQueryBoundP_bind_zero core hf hh hs _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (forsPkFromSigWith_pred (IsQueryBoundP · _ 0)
        (isQueryBoundP_pure _ · 0) isQueryBoundP_bind_zero core hf htl hh _ _ _) fun _ =>
        isQueryBoundP_bind_zero _ _ (GeneralHypertree.signFromPositionWithSecret_pred
          (IsQueryBoundP · _ 0) (isQueryBoundP_pure _ · 0) isQueryBoundP_bind_zero core hf htl hh
          hs _ _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

include hu ht in
/-- **Signing makes `p`-queries only at its `PRF_msg` and `H_msg` queries.** -/
theorem isQueryBoundP_romScheme_sign (e : core.SkSeed ≃ core.Y)
    (optRand : PublicKeyCore core → ProbComp core.Y) (pkSeedDist : ProbComp core.PkSeed)
    [SampleableType core.SkSeed] [SampleableType core.SkPrf] [DecidableEq core.Y]
    (pk : PublicKeyCore core) (sk : SecretKeyCore core) (msg : List Byte) {a b : ℕ}
    (ha : ∀ addrnd, p (.inr (.inr ⟨sk.skPrf, addrnd, msg⟩)) → 0 < a)
    (hb : ∀ R, p (.inr (.inl (.hmsg R sk.pkSeed sk.pkRoot msg))) → 0 < b) :
    IsQueryBoundP ((romScheme core e optRand pkSeedDist).sign pk sk msg) p (a + b) := by
  rw [romScheme_sign, ← zero_add (a + b)]
  exact isQueryBoundP_bind (isQueryBoundP_liftM_zero hu _) fun _ _ =>
    isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ _).2 (ha _)) fun _ _ =>
      isQueryBoundP_signInternalWithSecretRandomizerM ht e _ msg _ _ _ (hb _)

include ht in
/-- **Verification makes `p`-queries only at its `H_msg` query.** -/
theorem isQueryBoundP_romScheme_verify (e : core.SkSeed ≃ core.Y)
    (optRand : PublicKeyCore core → ProbComp core.Y) (pkSeedDist : ProbComp core.PkSeed)
    [SampleableType core.SkSeed] [SampleableType core.SkPrf] [DecidableEq core.Y]
    (pk : PublicKeyCore core) (msg : List Byte) (sig : GeneralScheme.SignatureCore vp core)
    {n : ℕ} (hn : p (.inr (.inl (.hmsg sig.randomness pk.pkSeed pk.pkRoot msg))) → 0 < n) :
    IsQueryBoundP ((romScheme core e optRand pkSeedDist).verify pk msg sig) p n :=
  have htl := isQueryBoundP_tl_zero ht pk.pkSeed
  have hf := fun a (_ : a.type ≤ 4) x => htl a [x]
  have hh := fun a (_ : a.type ≤ 4) l r => htl a [l, r]
  have htl := fun a (_ : a.type ≤ 4) => htl a
  isQueryBoundP_bind (n := n) (m := 0) ((isQueryBoundP_query_iff _ _ _).2 hn) fun _ _ =>
    isQueryBoundP_bind_zero _ _ (forsPkFromSigWith_pred (IsQueryBoundP · _ 0)
      (isQueryBoundP_pure _ · 0) isQueryBoundP_bind_zero core hf htl hh _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (GeneralHypertree.recoverFromPositionWith_pred
        (IsQueryBoundP · _ 0) (isQueryBoundP_pure _ · 0) isQueryBoundP_bind_zero core hf htl hh
        _ _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

end Counts

/-! ## The split program -/

section Split

open SignatureAlg Concrete

/-- Programs run in turn over a list, each making at most `k` `p`-queries, make at most
`length * k`. -/
theorem isQueryBoundP_list_mapM {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {p : ι → Prop} [DecidablePred p] {f : α → OracleComp spec β} {k : ℕ} :
    ∀ {l : List α}, (∀ a ∈ l, IsQueryBoundP (f a) p k) → IsQueryBoundP (l.mapM f) p (l.length * k)
  | [], _ => isQueryBoundP_pure _ _ _
  | a :: l, h => by
    rw [List.mapM_cons]
    exact isQueryBoundP_bind_le (h a List.mem_cons_self) (fun _ _ =>
      isQueryBoundP_bind_le (m := 0) (isQueryBoundP_list_mapM fun b hb => h b
        (List.mem_cons_of_mem a hb)) (fun _ _ => isQueryBoundP_pure _ _ _) le_rfl)
      (by rw [List.length_cons, Nat.succ_mul]; omega)

variable (vp) in
/-- A digest or block query of the signer. -/
@[expose] def Sha2SigHQuery : Sha2SigQuery vp → Prop
  | .dig _ => True
  | .blk .. => True
  | _ => False

noncomputable instance : DecidablePred (Sha2SigHQuery vp) := Classical.decPred _

/-- `H_msg` on the split interface makes its digest query and one query per MGF1 block. -/
theorem isQueryBoundP_sha2SubImpl_hmsg (r s root : Bytes vp.params.n) (msg : List Byte) :
    IsQueryBoundP (sha2SubImpl vp (.inl (.hmsg r s root msg))) (Sha2SigHQuery vp)
      (sha2MgfBlocks vp + 1) := by
  change IsQueryBoundP (query (spec := sha2SigSpec vp) (.dig (r, s, root, msg)) >>= fun _ => _) _ _
  refine isQueryBoundP_bind_le ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
    (fun _ _ => isQueryBoundP_bind_le (m := 0) ?_ (fun _ _ => isQueryBoundP_pure _ _ _) le_rfl)
    (Nat.add_comm _ _).le
  have := isQueryBoundP_list_mapM (k := 1) (p := Sha2SigHQuery vp)
    (l := (List.range (sha2MgfBlocks vp)).attach)
    (f := fun c => Vector.toList <$> sigBlkQuery vp (r, s, root, msg) c.1 (List.mem_range.1 c.2))
    fun c _ => by
      rw [isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  simpa using this

/-- A bound of a program of the signer queries is a bound of its lift to the split interface. -/
theorem isQueryBoundP_simulateQ_ofLift {α : Type} {X : OracleComp (sha2SigSpec vp) α}
    {p : Sha2SigQuery vp → Prop} [DecidablePred p] {q : (sha2SubSpec vp).Domain → Prop}
    [DecidablePred q] (hpq : ∀ s, q (.inr (.inl s)) ↔ p s) {n : ℕ} (h : IsQueryBoundP X p n) :
    IsQueryBoundP (simulateQ (QueryImpl.ofLift (sha2SigSpec vp) (OracleComp (sha2SubSpec vp))) X)
      q n := by
  have := h.simulateQ_of_step_le (q := q) (cost := 1)
    (impl := QueryImpl.ofLift (sha2SigSpec vp) (OracleComp (sha2SubSpec vp)))
    (fun s _ => (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
    (fun s hs => (isQueryBoundP_query_iff _ _ _).2 fun h => absurd ((hpq s).1 h) hs)
  simpa using this

variable (vp) in
/-- A step of `PRF_msg` of the signer. -/
@[expose] def Sha2SigPQuery : Sha2SigQuery vp → Prop
  | .inner _ => True
  | .outer _ => True
  | _ => False

noncomputable instance : DecidablePred (Sha2SigPQuery vp) := Classical.decPred _

variable (vp) in
/-- A signer query of the split interface satisfying `P`. -/
@[expose] def Sha2SubSigQuery (P : Sha2SigQuery vp → Prop) : (sha2SubSpec vp).Domain → Prop
  | .inr (.inl q) => P q
  | _ => False

variable (vp) in
/-- A role query of the split interface at a role satisfying `R`. -/
@[expose] def Sha2SubRQuery (R : Sha2Role vp → Prop) : (sha2SubSpec vp).Domain → Prop
  | .inr (.inr j) => R j
  | _ => False

noncomputable instance (P : Sha2SigQuery vp → Prop) : DecidablePred (Sha2SubSigQuery vp P) :=
  Classical.decPred _
noncomputable instance (R : Sha2Role vp → Prop) : DecidablePred (Sha2SubRQuery vp R) :=
  Classical.decPred _

variable (vp) in
/-- A typed `H_msg` query of the common interface. -/
@[expose] def Sha2CHmsgQuery : (sha2CommonSpec vp).Domain → Prop
  | .inr (.inl (.inl (.hmsg ..))) => True
  | _ => False

variable (vp) in
/-- A typed `PRF_msg` query of the common interface. -/
@[expose] def Sha2CPrfQuery : (sha2CommonSpec vp).Domain → Prop
  | .inr (.inl (.inr _)) => True
  | _ => False

variable (vp) in
/-- A role query of the common interface at a role satisfying `R`. -/
@[expose] def Sha2CRoleQuery (R : Sha2Role vp → Prop) : (sha2CommonSpec vp).Domain → Prop
  | .inr (.inr j) => R j
  | _ => False

noncomputable instance : DecidablePred (Sha2CHmsgQuery vp) := Classical.decPred _
noncomputable instance : DecidablePred (Sha2CPrfQuery vp) := Classical.decPred _
noncomputable instance (R : Sha2Role vp → Prop) : DecidablePred (Sha2CRoleQuery vp R) :=
  Classical.decPred _

/-- A query of the split interface outside the signer's queries satisfies no signer predicate. -/
theorem isQueryBoundP_sha2SubCommonImpl_sig_zero (P : Sha2SigQuery vp → Prop) [DecidablePred P]
    (t : (sha2CommonSpec vp).Domain) (hP : ∀ t', t = .inr (.inl t') →
      IsQueryBoundP (sha2SubImpl vp t') P 0) :
    IsQueryBoundP (sha2SubCommonImpl vp t) (Sha2SubSigQuery vp P) 0 := by
  rcases t with n | t | j
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim
  · exact isQueryBoundP_simulateQ_ofLift (p := P) (fun _ => Iff.rfl) (hP t rfl)
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim

/-- **Digest and block queries come from typed `H_msg` queries**, `B + 1` each. -/
theorem isQueryBoundP_simulateQ_sha2SubCommonImpl_h {α : Type}
    {X : OracleComp (sha2CommonSpec vp) α}
    {n : ℕ} (h : IsQueryBoundP X (Sha2CHmsgQuery vp) n) :
    IsQueryBoundP (simulateQ (sha2SubCommonImpl vp) X) (Sha2SubSigQuery vp (Sha2SigHQuery vp))
      (n * (sha2MgfBlocks vp + 1)) := by
  refine h.simulateQ_of_step_le (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with n | (((s | ⟨r, s, root, msg⟩) | y) | j) <;> try exact ht.elim
    exact isQueryBoundP_simulateQ_ofLift (p := Sha2SigHQuery vp) (fun _ => Iff.rfl)
      (isQueryBoundP_sha2SubImpl_hmsg ..)
  · refine isQueryBoundP_sha2SubCommonImpl_sig_zero _ t fun t' h' => ?_
    subst h'
    rcases t' with (⟨s, k, xs⟩ | ⟨r, s, root, msg⟩) | y
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim
    · exact (ht trivial).elim
    · exact isQueryBoundP_bind_zero _ _ ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim)
        fun _ => (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim

/-- **`PRF_msg` steps come from typed `PRF_msg` queries**, two each. -/
theorem isQueryBoundP_simulateQ_sha2SubCommonImpl_p {α : Type}
    {X : OracleComp (sha2CommonSpec vp) α} {n : ℕ} (h : IsQueryBoundP X (Sha2CPrfQuery vp) n) :
    IsQueryBoundP (simulateQ (sha2SubCommonImpl vp) X) (Sha2SubSigQuery vp (Sha2SigPQuery vp))
      (n * 2) := by
  refine h.simulateQ_of_step_le (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with n | ((s | y) | j) <;> try exact ht.elim
    exact isQueryBoundP_simulateQ_ofLift (p := Sha2SigPQuery vp) (fun _ => Iff.rfl)
      (isQueryBoundP_bind (n := 1) (m := 1) ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
        fun _ _ => (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
  · refine isQueryBoundP_sha2SubCommonImpl_sig_zero _ t fun t' h' => ?_
    subst h'
    rcases t' with (⟨s, k, xs⟩ | ⟨r, s, root, msg⟩) | y
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim
    · refine isQueryBoundP_bind_zero _ _ ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim)
        fun _ => isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
      simpa using isQueryBoundP_list_mapM (k := 0) (p := Sha2SigPQuery vp) fun c _ => by
        rw [isQueryBoundP_map_iff]
        exact (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim
    · exact (ht trivial).elim

/-- **Role queries come from role queries**, one each. -/
theorem isQueryBoundP_simulateQ_sha2SubCommonImpl_r (R : Sha2Role vp → Prop) {α : Type}
    {X : OracleComp (sha2CommonSpec vp) α} {n : ℕ}
    (h : IsQueryBoundP X (Sha2CRoleQuery vp R) n) :
    IsQueryBoundP (simulateQ (sha2SubCommonImpl vp) X) (Sha2SubRQuery vp R) n := by
  have := h.simulateQ_of_step_le (q := Sha2SubRQuery vp R) (cost := 1)
    (impl := sha2SubCommonImpl vp) (fun t ht => ?_)
    (fun t ht => ?_)
  · simpa using this
  · rcases t with n | t | j <;> try exact ht.elim
    exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · rcases t with n | t | j
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim
    · exact isQueryBoundP_simulateQ_ofLift (p := fun _ => False) (fun _ => Iff.rfl)
        (isQueryBoundP_false _ 0)
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h' => absurd h' ht

/-- A bound of a program of the scheme is a bound of its lift to the common interface. -/
theorem isQueryBoundP_simulateQ_liftTypedImpl {α : Type}
    {Y : OracleComp (unifSpec + hashSpec (sha2Core vp)) α}
    {p : (unifSpec + hashSpec (sha2Core vp)).Domain → Prop} [DecidablePred p]
    {q : (sha2CommonSpec vp).Domain → Prop} [DecidablePred q]
    (hu : ∀ n, q (.inl n) → p (.inl n)) (ht : ∀ t, q (.inr (.inl t)) → p (.inr t)) {n : ℕ}
    (h : IsQueryBoundP Y p n) :
    IsQueryBoundP (simulateQ (liftTypedImpl (ext := sha2RoleSpec vp)) Y) q n := by
  have := h.simulateQ_of_step_le (q := q) (cost := 1)
    (impl := liftTypedImpl (ext := sha2RoleSpec vp))
    (fun t _ => by rcases t with n | t <;>
      exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos) (fun t hp => ?_)
  · simpa using this
  · rcases t with n | t
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => absurd (hu n h) hp
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => absurd (ht t h) hp

variable (vp) in
/-- A typed `H_msg` query of the scheme. -/
@[expose] def Sha2THmsgQuery : (unifSpec + hashSpec (sha2Core vp)).Domain → Prop
  | .inr (.inl (.hmsg ..)) => True
  | _ => False

variable (vp) in
/-- A typed `PRF_msg` query of the scheme. -/
@[expose] def Sha2TPrfQuery : (unifSpec + hashSpec (sha2Core vp)).Domain → Prop
  | .inr (.inr _) => True
  | _ => False

noncomputable instance : DecidablePred (Sha2THmsgQuery vp) := Classical.decPred _
noncomputable instance : DecidablePred (Sha2TPrfQuery vp) := Classical.decPred _

variable {optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y}
  {pkSeedDist : ProbComp (sha2Core vp).PkSeed}
  {adv : UnforgeableAdversary (sha2RoleScheme vp optRand pkSeedDist)} {qh qs : ℕ}

/-- **Typed `H_msg` queries of the experiment**: one per signature and one for verification. -/
theorem isQueryBoundP_sha2CommonExperiment_hmsg (hadv : adv.RomQueryBound qh qs) :
    IsQueryBoundP (unforgeableTranscriptExperiment (sha2CommonAdv vp adv)) (Sha2CHmsgQuery vp)
      (qs + 1) := by
  have hl : ∀ {α : Type} {Y : OracleComp (unifSpec + hashSpec (sha2Core vp)) α} {n : ℕ},
      IsQueryBoundP Y (Sha2THmsgQuery vp) n →
        IsQueryBoundP (simulateQ (liftTypedImpl (ext := sha2RoleSpec vp)) Y)
          (Sha2CHmsgQuery vp) n :=
    isQueryBoundP_simulateQ_liftTypedImpl (fun _ h => h.elim) fun t h => by
      rcases t with (_ | _) | _ <;> first | exact h.elim | trivial
  refine isQueryBoundP_unforgeableTranscriptExperiment_mapOracles_add _ (fun pk => (hadv pk).2)
    (fun _ h => h.elim) (fun t _ => ?_) (hl ?_) (fun pk sk msg _ => hl ?_)
    (fun _ _ _ h => (h trivial).elim)
    (fun pk msg sig => hl ?_)
  · rcases t with n | j <;> exact (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim
  · exact isQueryBoundP_romScheme_keygen (fun _ h => h.elim) (fun _ _ _ h => h.elim) _ _ _
  · exact isQueryBoundP_romScheme_sign (a := 0) (b := 1) (fun _ h => h.elim)
      (fun _ _ _ h => h.elim) _ _ _ pk sk msg (fun _ h => h.elim) fun _ _ => Nat.one_pos
  · exact isQueryBoundP_romScheme_verify (fun _ _ _ h => h.elim) _ _ _ pk msg sig
      fun _ => Nat.one_pos

/-- **Typed `PRF_msg` queries of the experiment**: one per signature. -/
theorem isQueryBoundP_sha2CommonExperiment_prf (hadv : adv.RomQueryBound qh qs) :
    IsQueryBoundP (unforgeableTranscriptExperiment (sha2CommonAdv vp adv)) (Sha2CPrfQuery vp)
      qs := by
  have hl : ∀ {α : Type} {Y : OracleComp (unifSpec + hashSpec (sha2Core vp)) α} {n : ℕ},
      IsQueryBoundP Y (Sha2TPrfQuery vp) n →
        IsQueryBoundP (simulateQ (liftTypedImpl (ext := sha2RoleSpec vp)) Y) (Sha2CPrfQuery vp) n :=
    isQueryBoundP_simulateQ_liftTypedImpl (fun _ h => h.elim) fun t h => by
      rcases t with (_ | _) | _ <;> first | exact h.elim | trivial
  refine isQueryBoundP_unforgeableTranscriptExperiment_mapOracles_sign _ (fun pk => (hadv pk).2)
    (fun _ => trivial) (fun t => ?_) (hl ?_) (fun pk sk msg => hl ?_) (fun pk msg sig => hl ?_)
  · rcases t with n | j <;> exact (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim
  · exact isQueryBoundP_romScheme_keygen (fun _ h => h.elim) (fun _ _ _ h => h.elim) _ _ _
  · exact isQueryBoundP_romScheme_sign (a := 1) (b := 0) (fun _ h => h.elim)
      (fun _ _ _ h => h.elim) _ _ _ pk sk msg (fun _ _ => Nat.one_pos) fun _ h => h.elim
  · exact isQueryBoundP_romScheme_verify (fun _ _ _ h => h.elim) _ _ _ pk msg sig
      fun h => h.elim

/-- **Role queries of the experiment**: only the adversary's hash queries. -/
theorem isQueryBoundP_sha2CommonExperiment_role (R : Sha2Role vp → Prop)
    (hadv : adv.RomQueryBound qh qs) :
    IsQueryBoundP (unforgeableTranscriptExperiment (sha2CommonAdv vp adv)) (Sha2CRoleQuery vp R)
      qh := by
  have hl : ∀ {α : Type} (Y : OracleComp (unifSpec + hashSpec (sha2Core vp)) α),
      IsQueryBoundP (simulateQ (liftTypedImpl (ext := sha2RoleSpec vp)) Y)
        (Sha2CRoleQuery vp R) 0 := fun Y =>
    isQueryBoundP_simulateQ_liftTypedImpl (p := fun _ => False) (fun _ h => h.elim)
      (fun _ h => h.elim) (isQueryBoundP_false _ 0)
  refine (isQueryBoundP_unforgeableTranscriptExperiment_mapOracles_add _ (fun pk => (hadv pk).1)
    (fun t _ => ?_) (fun t ht => ?_) (hl _) (fun pk sk msg _ => (hl _).mono zero_le_one)
    (fun pk sk msg _ => hl _) (fun pk msg sig => hl _)).mono le_rfl
  · rcases t with n | j <;> exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · rcases t with n | j
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim
    · exact (ht trivial).elim

end Split

end SLHDSA.Security
