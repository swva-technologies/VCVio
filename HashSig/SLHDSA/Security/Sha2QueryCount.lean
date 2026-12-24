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
  `isQueryBoundP_romScheme_verify`.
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
    (ha : ∀ q, p (.inr (.inr q)) → 0 < a)
    (hb : ∀ R s root, p (.inr (.inl (.hmsg R s root msg))) → 0 < b) :
    IsQueryBoundP ((romScheme core e optRand pkSeedDist).sign pk sk msg) p (a + b) := by
  rw [romScheme_sign, ← zero_add (a + b)]
  exact isQueryBoundP_bind (isQueryBoundP_liftM_zero hu _) fun _ _ =>
    isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ _).2 (ha _)) fun _ _ =>
      isQueryBoundP_signInternalWithSecretRandomizerM ht e _ msg _ _ _ (hb _ _ _)

include ht in
/-- **Verification makes `p`-queries only at its `H_msg` query.** -/
theorem isQueryBoundP_romScheme_verify (e : core.SkSeed ≃ core.Y)
    (optRand : PublicKeyCore core → ProbComp core.Y) (pkSeedDist : ProbComp core.PkSeed)
    [SampleableType core.SkSeed] [SampleableType core.SkPrf] [DecidableEq core.Y]
    (pk : PublicKeyCore core) (msg : List Byte) (sig : GeneralScheme.SignatureCore vp core)
    {n : ℕ} (hn : ∀ R s root, p (.inr (.inl (.hmsg R s root msg))) → 0 < n) :
    IsQueryBoundP ((romScheme core e optRand pkSeedDist).verify pk msg sig) p n :=
  have htl := isQueryBoundP_tl_zero ht pk.pkSeed
  have hf := fun a (_ : a.type ≤ 4) x => htl a [x]
  have hh := fun a (_ : a.type ≤ 4) l r => htl a [l, r]
  have htl := fun a (_ : a.type ≤ 4) => htl a
  isQueryBoundP_bind (n := n) (m := 0) ((isQueryBoundP_query_iff _ _ _).2 (hn _ _ _)) fun _ _ =>
    isQueryBoundP_bind_zero _ _ (forsPkFromSigWith_pred (IsQueryBoundP · _ 0)
      (isQueryBoundP_pure _ · 0) isQueryBoundP_bind_zero core hf htl hh _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (GeneralHypertree.recoverFromPositionWith_pred
        (IsQueryBoundP · _ 0) (isQueryBoundP_pure _ · 0) isQueryBoundP_bind_zero core hf htl hh
        _ _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

end Counts

end SLHDSA.Security
