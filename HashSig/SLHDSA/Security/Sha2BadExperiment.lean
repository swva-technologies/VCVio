/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import HashSig.SLHDSA.Security.Sha2QueryCount
public import HashSig.SLHDSA.Security.Sha2Clash

/-!
# The bad event of the SHA-2 simulated world on the experiment

The simulated world with the signer's extra queries runs the unforgeability experiment, written on
the split interface, against an adversary over the roles. Key generation makes only uniform draws
and tweakable hashes (`allQueriesSatisfy_sha2SubKeygen`), and every later digest or block query is
at the public root, since the secret key carries it and the adversary makes no typed query
(`allQueriesSatisfy_sha2Run_rootOk`, `allQueriesSatisfy_sha2Verify_rootOk`). The run adds at most
`M = (qs + 1)(B + 1) + 2 qs + qh` answers at counted roles and `Mh = (qs + 1)(B + 1) + qh` at
`hmsg` roles, so its potential is at most `sha2BadBound vp qh qs`, and the bad event has at most
that probability (`prEvent_sha2TImpl_experiment_bad_le`).

## Main statements

* `prEvent_sha2TImpl_experiment_bad_le`: the bad event of the simulated world on the experiment.
-/

public section

open OracleComp OracleSpec SignatureAlg
open scoped ENNReal

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}

variable (vp) in
/-- A query of the scheme that key generation may make: a uniform draw or a tweakable hash. -/
@[expose] def Sha2TKeygenQuery : (unifSpec + hashSpec (sha2Core vp)).Domain → Prop
  | .inl _ => True
  | .inr (.inl (.thash ..)) => True
  | _ => False

noncomputable instance : DecidablePred (Sha2TKeygenQuery vp) := Classical.decPred _

variable (vp) in
/-- A query of the common interface that key generation may make. -/
@[expose] def Sha2CKeygenQuery : (sha2CommonSpec vp).Domain → Prop
  | .inl _ => True
  | .inr (.inl (.inl (.thash ..))) => True
  | _ => False

variable {optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y}
  {pkSeedDist : ProbComp (sha2Core vp).PkSeed}

/-- **Key generation on the split interface** makes only uniform draws and signer tweakable
hashes. -/
theorem allQueriesSatisfy_sha2SubKeygen :
    AllQueriesSatisfy (simulateQ (sha2SubCommonImpl vp)
      ((romScheme (sha2Core vp) (Equiv.refl _) optRand pkSeedDist).map
        (simulateQ' (liftTypedImpl (ext := sha2RoleSpec vp)))).keygen) (Sha2KeygenQuery vp) := by
  have h₀ := (isQueryBoundP_zero_iff _ (Sha2TKeygenQuery vp)).1
    (isQueryBoundP_romScheme_keygen (p := fun t => ¬Sha2TKeygenQuery vp t)
      (fun _ h => h trivial) (fun _ _ _ h => h trivial) (Equiv.refl _) optRand pkSeedDist)
  change AllQueriesSatisfy (simulateQ (sha2SubCommonImpl vp)
    (simulateQ (liftTypedImpl (ext := sha2RoleSpec vp)) _)) _
  refine (h₀.simulateQ (Q := Sha2CKeygenQuery vp) fun t ht => ?_).simulateQ fun t ht => ?_
  · rcases t with n | (((s | _) | _)) <;> first | exact ht.elim |
      exact (allQueriesSatisfy_query_iff _ _).2 trivial
  · rcases t with n | (((s | _) | _) | j) <;> first | exact ht.elim |
      exact (allQueriesSatisfy_query_iff _ _).2 trivial

variable (vp) in
/-- A query of the common interface whose typed `H_msg` query, if it is one, is at root `ρ`. -/
@[expose] def Sha2CRootOk (ρ : Bytes vp.params.n) : (sha2CommonSpec vp).Domain → Prop
  | .inr (.inl (.inl (.hmsg _ _ root _))) => root = ρ
  | _ => True

variable (vp) in
/-- A typed `H_msg` query of the scheme at a root other than `ρ`. -/
@[expose] def Sha2TRootOff (ρ : Bytes vp.params.n) :
    (unifSpec + hashSpec (sha2Core vp)).Domain → Prop
  | .inr (.inl (.hmsg _ _ root _)) => root ≠ ρ
  | _ => False

noncomputable instance (ρ : Bytes vp.params.n) : DecidablePred (Sha2CRootOk vp ρ) :=
  Classical.decPred _
noncomputable instance (ρ : Bytes vp.params.n) : DecidablePred (Sha2TRootOff vp ρ) :=
  Classical.decPred _
noncomputable instance (ρ : (sha2Core vp).Y) : DecidablePred (Sha2CRootOk vp ρ) :=
  Classical.decPred _
noncomputable instance (ρ : (sha2Core vp).Y) : DecidablePred (Sha2TRootOff vp ρ) :=
  Classical.decPred _

/-- A typed `H_msg` query at root `ρ`, on the split interface, makes only queries at root `ρ`. -/
theorem allQueriesSatisfy_sha2SubCommonImpl_root {ρ : Bytes vp.params.n}
    (t : (sha2CommonSpec vp).Domain) (ht : Sha2CRootOk vp ρ t) :
    AllQueriesSatisfy (sha2SubCommonImpl vp t) (Sha2Allowed vp ρ) := by
  rcases t with n | (((⟨s, k, xs⟩ | ⟨r, s, root, msg⟩) | y) | j)
  · exact (allQueriesSatisfy_query_iff _ _).2 trivial
  · exact (allQueriesSatisfy_query_iff _ _).2 trivial
  · have hr : root = ρ := ht
    subst hr
    refine AllQueriesSatisfy.simulateQ (P := fun q => Sha2Allowed vp root (.inr (.inl q))) ?_
      fun q hq => (allQueriesSatisfy_query_iff _ _).2 hq
    refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 rfl) fun _ =>
      allQueriesSatisfy_bind (allQueriesSatisfy_list_mapM fun c _ => ?_) fun _ =>
        allQueriesSatisfy_pure _ _
    rw [allQueriesSatisfy_map_iff]
    exact (allQueriesSatisfy_query_iff _ _).2 rfl
  · refine AllQueriesSatisfy.simulateQ (P := fun q => Sha2Allowed vp ρ (.inr (.inl q))) ?_
      fun q hq => (allQueriesSatisfy_query_iff _ _).2 hq
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 trivial) fun _ =>
      (allQueriesSatisfy_query_iff _ _).2 trivial
  · exact (allQueriesSatisfy_query_iff _ _).2 trivial

variable (vp) in
/-- **The bound on the bad event** for `qh` hash and `qs` signing queries: with
`M = (qs + 1)(B + 1) + 2 qs + qh` answers at counted roles and `Mh = (qs + 1)(B + 1) + qh` at
`hmsg` roles, `M² / |digests| + Mh / |n-byte strings|`. -/
@[expose] noncomputable def sha2BadBound (qh qs : ℕ) : ℝ≥0∞ :=
  (((qs + 1) * (sha2MgfBlocks vp + 1) + qs * 2 + qh : ℕ) : ℝ≥0∞) ^ 2 *
      (Nat.card (Bytes (sha2Dl vp)) : ℝ≥0∞)⁻¹ +
    (((qs + 1) * (sha2MgfBlocks vp + 1) + qh : ℕ) : ℝ≥0∞) *
      (Nat.card (Bytes vp.params.n) : ℝ≥0∞)⁻¹

/-- The bound on the bad event is finite. -/
theorem sha2BadBound_ne_top (qh qs : ℕ) : sha2BadBound vp qh qs ≠ ⊤ := by
  unfold sha2BadBound
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
    ?_, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_⟩ <;>
    exact ENNReal.inv_ne_top.2 (by simp [Nat.card_eq_fintype_card, Fintype.card_ne_zero])

/-- The potential at counts of at most `M` and `Mh` answers. -/
theorem sha2Pot_le_of_encard_le {E : (sha2ExtSpec vp).QueryCache} {M Mh : ℕ}
    (hM : (sha2RoleSet vp (Sha2Role.Counted vp) E).encard ≤ M)
    (hMh : (sha2RoleSet vp (Sha2Role.IsHmsg vp) E).encard ≤ Mh) :
    sha2Pot E ≤ (M : ℝ≥0∞) ^ 2 * (Nat.card (Bytes (sha2Dl vp)) : ℝ≥0∞)⁻¹ +
      (Mh : ℝ≥0∞) * (Nat.card (Bytes vp.params.n) : ℝ≥0∞)⁻¹ := by
  unfold sha2Pot sha2Cnt sha2HCnt
  gcongr
  · exact_mod_cast ENat.toENNReal_le.2 hM
  · exact_mod_cast ENat.toENNReal_le.2 hMh

/-- The signer's typed queries at a key pair whose secret key carries the public root, against
an adversary over the roles, are at that root. -/
theorem allQueriesSatisfy_sha2Run_rootOk
    (A : UnforgeableAdversary (sha2RoleScheme vp optRand pkSeedDist))
    (pk : PublicKeyCore (sha2Core vp)) (sk : SecretKeyCore (sha2Core vp))
    (hr : sk.pkRoot = pk.pkRoot) :
    AllQueriesSatisfy (((romScheme (sha2Core vp) (Equiv.refl _) optRand pkSeedDist).map
        (simulateQ' (liftTypedImpl (ext := sha2RoleSpec vp)))).runWithSigningOracle pk sk
          ((sha2CommonAdv vp A).main pk)) (Sha2CRootOk vp pk.pkRoot) := by
  refine (isQueryBoundP_zero_iff _ _).1 ?_
  rw [sha2CommonAdv, UnforgeableAdversary.mapOracles_main]
  refine isQueryBoundP_runWithSigningOracle_simulateQ_addLift _ pk sk liftRawImpl
    (p := fun _ => False) (isQueryBoundP_false _ 0) (fun _ h => h.elim) (fun t _ => ?_)
    (fun _ h => h.elim) fun msg _ => ?_
  · rcases t with n | j <;> exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h trivial).elim
  · change IsQueryBoundP (simulateQ (liftTypedImpl (ext := sha2RoleSpec vp)) _) _ _
    refine isQueryBoundP_simulateQ_liftTypedImpl (p := Sha2TRootOff vp pk.pkRoot)
      (fun _ h => h trivial) (fun t h => ?_) ?_
    · rcases t with ((_ | ⟨_, _, root, _⟩) | _) <;> first | exact (h trivial).elim | exact h
    · exact isQueryBoundP_romScheme_sign (a := 0) (b := 0) (fun _ h => h.elim)
        (fun _ _ _ h => h.elim) _ _ _ pk sk msg (fun _ h => h.elim) fun _ h => (h hr).elim

/-- The verifier's typed query is at the public root. -/
theorem allQueriesSatisfy_sha2Verify_rootOk (pk : PublicKeyCore (sha2Core vp)) (msg : List Byte)
    (sig : GeneralScheme.SignatureCore vp (sha2Core vp)) :
    AllQueriesSatisfy (((romScheme (sha2Core vp) (Equiv.refl _) optRand pkSeedDist).map
        (simulateQ' (liftTypedImpl (ext := sha2RoleSpec vp)))).verify pk msg sig)
      (Sha2CRootOk vp pk.pkRoot) := by
  refine (isQueryBoundP_zero_iff _ _).1 ?_
  change IsQueryBoundP (simulateQ (liftTypedImpl (ext := sha2RoleSpec vp)) _) _ _
  refine isQueryBoundP_simulateQ_liftTypedImpl (p := Sha2TRootOff vp pk.pkRoot)
    (fun _ h => h trivial) (fun t h => ?_) ?_
  · rcases t with ((_ | ⟨_, _, root, _⟩) | _) <;> first | exact (h trivial).elim | exact h
  · exact isQueryBoundP_romScheme_verify (fun _ _ _ h => h.elim) _ _ _ pk msg sig
      fun h => (h rfl).elim

/-- **The bad event of the simulated world on the experiment.** At a fixed public seed, against an
adversary over the roles making at most `qh` hash and `qs` signing queries, the run of the
simulated world with the signer's extra queries on the experiment ends in a bad state with
probability at most `sha2BadBound vp qh qs`. -/
theorem prEvent_sha2TImpl_experiment_bad_le (hS : Sha2Shape vp) {pkSeed : (sha2Core vp).PkSeed}
    {A : UnforgeableAdversary (sha2RoleScheme vp optRand (pure pkSeed))} {qh qs : ℕ}
    (hadv : A.RomQueryBound qh qs) :
    Pr{let z ← (simulateQ (sha2TImpl vp true) (simulateQ (sha2SubCommonImpl vp)
        (unforgeableTranscriptExperiment (sha2CommonAdv vp A)))).run (Sha2SimState.init vp, ∅)}[
      sha2Bad z.2] ≤ sha2BadBound vp qh qs := by
  have hcnt := (((isQueryBoundP_simulateQ_sha2SubCommonImpl_h
    (isQueryBoundP_sha2CommonExperiment_hmsg hadv)).or
    (isQueryBoundP_simulateQ_sha2SubCommonImpl_p (isQueryBoundP_sha2CommonExperiment_prf hadv))).or
    (isQueryBoundP_simulateQ_sha2SubCommonImpl_r (Sha2Role.Counted vp)
      (isQueryBoundP_sha2CommonExperiment_role (Sha2Role.Counted vp) hadv))).of_imp
    (p := Sha2SubRoleQuery vp (Sha2Role.Counted vp)) fun t ht => by
      rcases t with n | (q | j)
      · exact ht.elim
      · cases q <;> first | exact (ht).elim | exact .inl (.inl trivial) | exact .inl (.inr trivial)
      · exact .inr ht
  have hh := ((isQueryBoundP_simulateQ_sha2SubCommonImpl_h
    (isQueryBoundP_sha2CommonExperiment_hmsg hadv)).or
    (isQueryBoundP_simulateQ_sha2SubCommonImpl_r (Sha2Role.IsHmsg vp)
      (isQueryBoundP_sha2CommonExperiment_role (Sha2Role.IsHmsg vp) hadv))).of_imp
    (p := Sha2SubRoleQuery vp (Sha2Role.IsHmsg vp)) fun t ht => by
      rcases t with n | (q | j)
      · exact ht.elim
      · cases q <;> first | exact (ht).elim | exact .inl trivial
      · exact .inr ht
  have hpot : ∀ z ∈ support ((simulateQ (sha2TImpl vp true) (simulateQ (sha2SubCommonImpl vp)
      (unforgeableTranscriptExperiment (sha2CommonAdv vp A)))).run (Sha2SimState.init vp, ∅)),
      sha2Pot z.2.2 ≤ sha2BadBound vp qh qs := fun z hz => by
    have h0 : ∀ R : Sha2Role vp → Prop, sha2RoleSet vp R
        (∅ : (sha2ExtSpec vp).QueryCache) = ∅ := fun R => by
      ext j
      simp [sha2RoleSet]
    refine sha2Pot_le_of_encard_le ?_ ?_
    · simpa [h0] using sha2RoleSet_encard_le_of_mem_support_run_simulateQ_sha2TImpl
        (Sha2Role.Counted vp) (fun _ _ _ h => h) hcnt hz
    · simpa [h0] using sha2RoleSet_encard_le_of_mem_support_run_simulateQ_sha2TImpl
        (Sha2Role.IsHmsg vp) (fun _ _ _ h => h) hh hz
  have key : Pr{let z ← (simulateQ (sha2TImpl vp true) (simulateQ (sha2SubCommonImpl vp)
      (unforgeableTranscriptExperiment (sha2CommonAdv vp A)))).run (Sha2SimState.init vp, ∅)}[
        sha2Bad z.2 ∧ sha2Pot z.2.2 ≤ sha2BadBound vp qh qs] ≤ sha2BadBound vp qh qs := by
    rw [unforgeableTranscriptExperiment_def, simulateQ_bind]
    refine prEvent_sha2TImpl_bind_bad_le hS (sha2BadBound_ne_top qh qs) (fun b => b.1.pkRoot)
      allQueriesSatisfy_sha2SubKeygen fun b hb => ?_
    have hb' := support_simulateQ_subset _ _ (support_simulateQ_subset _ _ hb)
    rw [romScheme_keygen_pure] at hb'
    obtain ⟨-, -, hr⟩ := pkSeed_eq_of_mem_support_romKeygenAt hb'
    obtain ⟨pk, sk⟩ := b
    refine AllQueriesSatisfy.simulateQ (P := Sha2CRootOk vp pk.pkRoot) ?_
      fun t ht => allQueriesSatisfy_sha2SubCommonImpl_root t ht
    exact allQueriesSatisfy_bind (allQueriesSatisfy_sha2Run_rootOk A pk sk hr) fun _ =>
      allQueriesSatisfy_bind (allQueriesSatisfy_sha2Verify_rootOk pk _ _) fun _ =>
        allQueriesSatisfy_pure _ _
  exact (prEvent_mono_of_support _ _ _ fun z hz hb => ⟨hb, hpot z hz⟩).trans key

end SLHDSA.Security
