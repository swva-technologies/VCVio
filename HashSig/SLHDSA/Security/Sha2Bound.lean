/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import HashSig.SLHDSA.Security.Sha2TypedBound
public import HashSig.SLHDSA.Security.Sha2BadExperiment
public import HashSig.SLHDSA.Security.Sha2Clash
public import HashSig.SLHDSA.Security.ByteConformance
public import HashSig.SLHDSA.Security.EncodedTargets

/-!
# SLH-DSA over SHA-256 and SHA-512 random oracles: the unforgeability bound

FIPS 205 instantiates the hash functions of the SHA-2 parameter sets with SHA-256 and SHA-512 at
the layouts of §11.2: the tweakable hash and `PRF` with `PK.seed` padded to a block, `PRF_msg` as
HMAC, and `H_msg` as MGF1 over a digest of `R ‖ PK.seed ‖ PK.root ‖ M`.
`HashSig.SLHDSA.Security.Sha2Model` states SLH-DSA with SHA-256 and SHA-512 as random oracles on
byte strings at those layouts (`sha2RomScheme`, `sha2StrongAdvantage`), and
`HashSig.SLHDSA.Security.Sha2Conformance` shows that answering the oracle by SHA-256 and SHA-512
gives FIPS 205's SHA-2 key generation, signing and verification. This module bounds the strong
forging advantage in that model (SUF-CMA).

## The bound

For `n ≤ 32`, address fields within the widths of the compressed `ADRSc`, and MGF1 blocks with
distinct counters and at least one of them (all true at the FIPS 205 sets), an adversary making
at most `qh` queries of the SHA-2 oracle and `qs` signing queries makes a strong forgery with
probability at most

`securityBound p (256 ^ n) 2 1 qh qs + sha2BadBound vp qh qs + 3 / 256 ^ n`

(`sha2StrongAdvantage_le_sha2Bound`, and `sha2StrongAdvantage_le_sha2Bound_validatedParams` at
the FIPS 205 sets). The first term is the bound of the three-oracle model. The second,
`M² / 2^(8 dl) + Mh / 256 ^ n` with `dl` the digest length, `M = (qs + 1)(B + 1) + 2 qs + qh`,
`Mh = (qs + 1)(B + 1) + qh` and `B` the number of MGF1 blocks, is for the simulation of the
oracle by its roles to go wrong: a fresh digest that lands on a string or digest already present
(`M² / 2^(8 dl)`), or a fresh `H_msg` digest that begins with the public root, so that a string
built on it can read as an `H_msg` string (`Mh / 256 ^ n`). The third is the probability that the uniform public seed
is one of `0^n`, `0x36^n` and `0x5c^n`, at which an `H_msg` string can read as a tweakable-hash
string or an HMAC string. `optRand` is arbitrary: the bound holds in hedged and deterministic
signing.

## The proof

At a seed that is not weak, the routed adversary over the roles of the oracle
(`sha2StrongAdvantage_pure_le_of_not_weak`) plays in the role world, which the simulated world
dominates until a bad event (`prEvent_simulateQ_sha2W1SubImpl_le`). The bad event has probability
at most `sha2BadBound` (`prEvent_sha2TImpl_experiment_bad_le`). Without the signer's extra
queries the simulated world is the three-oracle model against the routed adversary
(`prEvent_sha2TImpl_experiment_strongWins_le`).

## The model

The model treats SHA-256 and SHA-512 as random oracles on whole messages. They are
Merkle–Damgård hashes, and the model hides their length-extension structure; for SLH-DSA's use of
SHA-2 see eprint 2022/1061. The bound says nothing about attacks on the compression function.
-/

public section

open OracleComp OracleSpec SignatureAlg MeasureTheory
open scoped ENNReal

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}
  {optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y}

variable (vp) in
/-- The bound of the SHA-2 model at a public seed that is not weak:
`securityBound vp.params (256 ^ n) 2 1 qh qs + sha2BadBound vp qh qs`. -/
noncomputable abbrev sha2Bound (qh qs : ℕ) : ℝ≥0∞ :=
  securityBound vp.params (256 ^ vp.params.n) 2 1 qh qs + sha2BadBound vp qh qs

/-- **SLH-DSA over SHA-256 and SHA-512 random oracles, at a public seed that is not weak.** For
`n ≤ 32`, address fields within the widths of the compressed `ADRSc`, MGF1 blocks with distinct
counters and at least one of them, an adversary against `sha2RomScheme` at a public seed other
than `0^n`, `0x36^n` and `0x5c^n`, making at most `qh` queries of the SHA-2 oracle and `qs`
signing queries, makes a strong forgery with probability at most `sha2Bound vp qh qs`. `optRand`
is arbitrary: the bound holds in hedged and deterministic signing. -/
theorem sha2StrongAdvantage_pure_le_sha2Bound (hn : vp.params.n ≤ 32)
    (hb : ApprovedAddressBounds vp.params) (hS : Sha2Shape vp) (hB : 0 < sha2MgfBlocks vp)
    {pkSeed : (sha2Core vp).PkSeed} (hw : ¬IsWeakSha2Seed pkSeed)
    (adv : StrongUnforgeableAdversary (sha2RomScheme vp optRand (pure pkSeed))) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    sha2StrongAdvantage vp adv ≤ sha2Bound vp qh qs := by
  set A := sha2RouteAdv vp hn adv.toUnforgeableAdversary
  have hA : A.RomQueryBound qh qs := romQueryBound_sha2RouteAdv hn hadv
  set oa := simulateQ (sha2SubCommonImpl vp) (unforgeableTranscriptExperiment (sha2CommonAdv vp A))
  have h1 := (run_simulateQ_sha2W1Impl_evalDistEq
    (unforgeableTranscriptExperiment (sha2CommonAdv vp A)) ∅).prEvent_eq
      (fun z => z.1.strongWins = true)
  have h2 := prEvent_simulateQ_sha2W1SubImpl_le oa (fun z => z.1.strongWins = true)
  have h3 := (fst_map_run_simulateQ_sha2TImpl_extra vp oa (Sha2SimState.init vp, ∅)).prEvent_eq
    (fun t => t.strongWins = true)
  simp only [Functor.map_map] at h3
  have hY : Nat.card (sha2Core vp).Y = 256 ^ vp.params.n := natCard_sha2Primitives_y _
  refine (sha2StrongAdvantage_pure_le_of_not_weak hn hw adv).trans ?_
  rw [run_simulateQ_sha2W1Impl_eq, h1]
  refine h2.trans ((prEvent_or_le _ _ _).trans (add_le_add ?_
    (prEvent_sha2TImpl_experiment_bad_le hS hA)))
  rw [h3]
  have h4 := prEvent_sha2TImpl_experiment_strongWins_le hB hb A hA
  rw [hY] at h4
  exact h4

/-! ## Every public seed -/

variable (vp) in
/-- The weak public seeds. -/
@[expose] def sha2WeakSet : Set (sha2Core vp).PkSeed := {s | IsWeakSha2Seed s}

/-- At every public seed, the strong advantage is at most `sha2Bound vp qh qs`, plus one at a
weak seed. -/
theorem sha2StrongAdvantage_pure_le_sha2Bound_add (hn : vp.params.n ≤ 32)
    (hb : ApprovedAddressBounds vp.params) (hS : Sha2Shape vp) (hB : 0 < sha2MgfBlocks vp)
    (pkSeed : (sha2Core vp).PkSeed)
    (adv : StrongUnforgeableAdversary (sha2RomScheme vp optRand (pure pkSeed))) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    sha2StrongAdvantage vp adv ≤
      sha2Bound vp qh qs + (sha2WeakSet vp).indicator 1 pkSeed := by
  by_cases hw : IsWeakSha2Seed pkSeed
  · rw [Set.indicator_of_mem (show pkSeed ∈ sha2WeakSet vp from hw), Pi.one_apply,
      sha2StrongAdvantage_eq]
    exact (prEvent_le_one _).trans le_add_self
  · rw [Set.indicator_of_notMem (show pkSeed ∉ sha2WeakSet vp from hw), add_zero]
    exact sha2StrongAdvantage_pure_le_sha2Bound hn hb hS hB hw adv hadv

/-- The SHA-2 evaluation leaves a lifted sampling program unchanged. -/
theorem simulateQ_sha2Impl_liftM {α : Type} (oa : ProbComp α) :
    simulateQ (sha2Impl vp) (liftM oa : OracleComp (unifSpec + hashSpec (sha2Core vp)) α) =
      liftM oa := by
  rw [sha2Impl, QueryImpl.simulateQ_add_liftM_left, ← OracleComp.liftComp_eq_liftM]
  rfl

/-- The strong unforgeability experiment of `sha2RomScheme` draws the public seed and then runs
the experiment of `sha2RomScheme` at that seed, against the same adversary program. -/
theorem strongUnforgeableExperiment_sha2RomScheme
    (optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y)
    (pkSeedDist : ProbComp (sha2Core vp).PkSeed)
    (adv : StrongUnforgeableAdversary (sha2RomScheme vp optRand pkSeedDist)) :
    strongUnforgeableExperiment adv =
      liftM pkSeedDist >>= fun pkSeed =>
        strongUnforgeableExperiment
          (⟨adv.main⟩ : StrongUnforgeableAdversary (sha2RomScheme vp optRand (pure pkSeed))) := by
  simp only [strongUnforgeableExperiment, sha2RomScheme, SignatureAlg.map_keygen, romScheme,
    simulateQ_bind, simulateQ_sha2Impl_liftM, bind_assoc, liftM_pure, pure_bind]
  rfl

/-- **Averaging over the public seed.** A bound `β pkSeed` on the strong advantage of every
adversary against `sha2RomScheme` at each public seed, under a query budget, bounds the strong
advantage at the seed distribution `pkSeedDist` by the average of `β`. -/
theorem sha2StrongAdvantage_le_lintegral [MeasurableSpace (sha2Core vp).PkSeed]
    [DiscreteMeasurableSpace (sha2Core vp).PkSeed]
    (pkSeedDist : ProbComp (sha2Core vp).PkSeed) (β : (sha2Core vp).PkSeed → ℝ≥0∞) {qh qs : ℕ}
    (h : ∀ pkSeed (adv : StrongUnforgeableAdversary (sha2RomScheme vp optRand (pure pkSeed))),
      adv.RomQueryBound qh qs → sha2StrongAdvantage vp adv ≤ β pkSeed)
    (adv : StrongUnforgeableAdversary (sha2RomScheme vp optRand pkSeedDist))
    (hb : adv.RomQueryBound qh qs) :
    sha2StrongAdvantage vp adv ≤ ∫⁻ pkSeed, β pkSeed ∂𝒟[pkSeedDist] := by
  rw [sha2StrongAdvantage_def, strongUnforgeableAdvantage,
    strongUnforgeableExperiment_sha2RomScheme, ProbCompRuntime.rom_evalDist_bind_liftM,
    Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable]
  refine lintegral_mono fun pkSeed => ?_
  have := h pkSeed ⟨adv.main⟩ hb
  rwa [sha2StrongAdvantage_def, strongUnforgeableAdvantage] at this

variable (vp) in
/-- The three weak seeds `0^n`, `0x36^n` and `0x5c^n`. -/
@[expose] def sha2WeakSeeds : List (Bytes vp.params.n) :=
  [Vector.replicate _ 0, Vector.replicate _ 0x36, Vector.replicate _ 0x5c]

/-- A seed is weak exactly when it is one of the three weak seeds. -/
theorem isWeakSha2Seed_iff_mem (s : Bytes vp.params.n) :
    IsWeakSha2Seed s ↔ s ∈ sha2WeakSeeds vp := by
  simp only [IsWeakSha2Seed, sha2WeakSeeds, List.mem_cons, List.not_mem_nil, or_false,
    ← Vector.toList_replicate, Vector.toList_inj]

/-- The node strings number `256 ^ n`. -/
theorem fintypeCard_bytes (k : ℕ) : Fintype.card (Bytes k) = 256 ^ k := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (arrayVectorEquivFin UInt8 k), Nat.card_fun,
    Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-- A uniform public seed is weak with probability at most `3 / 256 ^ n`. -/
theorem lintegral_isWeakSha2Seed_le [MeasurableSpace (sha2Core vp).PkSeed]
    [DiscreteMeasurableSpace (sha2Core vp).PkSeed] :
    ∫⁻ pkSeed, (sha2WeakSet vp).indicator 1 pkSeed
        ∂𝒟[($ᵗ (sha2Core vp).PkSeed : ProbComp _)] ≤ 3 / (256 ^ vp.params.n : ℕ) := by
  rw [lintegral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _),
    ← prEvent_eq_evalDist_of_discrete]
  refine (le_of_eq_of_le (prEvent_congr _ _ _ fun s => isWeakSha2Seed_iff_mem s)
    (SampleableType.prEvent_uniformSample_mem_le (α := Bytes vp.params.n) _)).trans ?_
  rw [fintypeCard_bytes]
  simp [sha2WeakSeeds]

/-! ## The uniform public seed -/

/-- **SLH-DSA over SHA-256 and SHA-512 random oracles.** For `n ≤ 32`, address fields within the
widths of the compressed `ADRSc`, MGF1 blocks with distinct counters and at least one of them, an
adversary against `sha2RomScheme` with the public seed drawn uniformly, as FIPS 205 prescribes,
making at most `qh` queries of the SHA-2 oracle and `qs` signing queries makes a strong forgery
with probability at most `sha2Bound vp qh qs + 3 / 256 ^ n`. The last term is the probability of
a weak seed. `optRand` is arbitrary: the bound holds in hedged and deterministic signing. -/
theorem sha2StrongAdvantage_le_sha2Bound (hn : vp.params.n ≤ 32)
    (hb : ApprovedAddressBounds vp.params) (hS : Sha2Shape vp) (hB : 0 < sha2MgfBlocks vp)
    (adv : StrongUnforgeableAdversary (sha2RomScheme vp optRand ($ᵗ (sha2Core vp).PkSeed)))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    sha2StrongAdvantage vp adv ≤ sha2Bound vp qh qs + 3 / (256 ^ vp.params.n : ℕ) := by
  let _ : MeasurableSpace (sha2Core vp).PkSeed := ⊤
  have _ : DiscreteMeasurableSpace (sha2Core vp).PkSeed := ⟨fun _ => trivial⟩
  refine (sha2StrongAdvantage_le_lintegral _ _ (fun pkSeed _ hadv' =>
    sha2StrongAdvantage_pure_le_sha2Bound_add hn hb hS hB pkSeed _ hadv') adv hadv).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const]
  gcongr
  · exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)
  · exact lintegral_isWeakSha2Seed_le

/-- The forging advantage against `sha2RomScheme` with the public seed drawn uniformly is at most
the bound of `sha2StrongAdvantage_le_sha2Bound`. -/
theorem sha2Advantage_le_sha2Bound (hn : vp.params.n ≤ 32)
    (hb : ApprovedAddressBounds vp.params) (hS : Sha2Shape vp) (hB : 0 < sha2MgfBlocks vp)
    (adv : UnforgeableAdversary (sha2RomScheme vp optRand ($ᵗ (sha2Core vp).PkSeed)))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    sha2Advantage vp adv ≤ sha2Bound vp qh qs + 3 / (256 ^ vp.params.n : ℕ) :=
  (sha2Advantage_le_sha2StrongAdvantage adv).trans
    (sha2StrongAdvantage_le_sha2Bound hn hb hS hB ⟨adv.main⟩ hadv)

/-! ## The FIPS 205 parameter sets -/

/-- The shape of the SHA-2 layouts holds at every FIPS 205 parameter set. -/
theorem sha2Shape_validatedParams (set : FipsParameterSet) : Sha2Shape set.validatedParams :=
  ⟨by cases set <;> decide, by cases set <;> decide⟩

/-- Every FIPS 205 parameter set has at least one MGF1 block. -/
theorem sha2MgfBlocks_pos_validatedParams (set : FipsParameterSet) :
    0 < sha2MgfBlocks set.validatedParams := by
  cases set <;> decide

/-- **SLH-DSA-SHA2 over SHA-256 and SHA-512 random oracles, at the FIPS 205 parameter sets.**
At a FIPS 205 parameter set (the model is the one of the six SHA-2 sets), with the public seed
drawn uniformly, an adversary making at most `qh` queries of the SHA-2 oracle and `qs` signing
queries makes a strong forgery with probability at most
`securityBound p (256 ^ n) 2 1 qh qs + sha2BadBound p qh qs + 3 / 256 ^ n`. `optRand` is
arbitrary: the bound holds in hedged (`opt_rand` uniform) and deterministic
(`opt_rand = PK.seed`) signing. -/
theorem sha2StrongAdvantage_le_sha2Bound_validatedParams (set : FipsParameterSet)
    {optRand : PublicKeyCore (sha2Core set.validatedParams) →
      ProbComp (sha2Core set.validatedParams).Y}
    (adv : StrongUnforgeableAdversary (sha2RomScheme set.validatedParams optRand
      ($ᵗ (sha2Core set.validatedParams).PkSeed)))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    sha2StrongAdvantage set.validatedParams adv ≤ sha2Bound set.validatedParams qh qs +
      3 / (256 ^ set.validatedParams.params.n : ℕ) :=
  sha2StrongAdvantage_le_sha2Bound set.n_le_32 (fipsApprovedAddressBounds set)
    (sha2Shape_validatedParams set) (sha2MgfBlocks_pos_validatedParams set) adv hadv

/-- The existential form of `sha2StrongAdvantage_le_sha2Bound_validatedParams`. -/
theorem sha2Advantage_le_sha2Bound_validatedParams (set : FipsParameterSet)
    {optRand : PublicKeyCore (sha2Core set.validatedParams) →
      ProbComp (sha2Core set.validatedParams).Y}
    (adv : UnforgeableAdversary (sha2RomScheme set.validatedParams optRand
      ($ᵗ (sha2Core set.validatedParams).PkSeed)))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    sha2Advantage set.validatedParams adv ≤ sha2Bound set.validatedParams qh qs +
      3 / (256 ^ set.validatedParams.params.n : ℕ) :=
  sha2Advantage_le_sha2Bound set.n_le_32 (fipsApprovedAddressBounds set)
    (sha2Shape_validatedParams set) (sha2MgfBlocks_pos_validatedParams set) adv hadv

end SLHDSA.Security
