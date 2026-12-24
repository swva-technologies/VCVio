/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import HashSig.SLHDSA.Security.Sha2ExtraCharge

/-!
# The bad event of the SHA-2 simulated world

The simulated world with the signer's extra queries (`sha2TImpl true`) ends in a state whose
sources disagree (`sha2Bad`) rarely. Its run has the law of the deferred world's run followed by
the extra queries of its log (`sha2DeferRun_evalDistEq`); the deferred world charges leaving its
good states to the potential (`sha2DTImpl_isChargedStep`) and so do the extra queries
(`prEvent_sha2Extras_bad_le`). From a good state, a run whose queries are those of the public
root `ρ` therefore ends in a bad state of potential at most `K` with probability at most `K` less
the starting potential (`prEvent_sha2TImpl_bad_le`).

## Main statements

* `prEvent_sha2TImpl_bad_le`: the bad event of the simulated world, charged to the potential.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}

/-- The simulated world's run is the run of the simulator in the random oracle model. -/
theorem run_simulateQ_sha2TImpl (extra : Bool) {α : Type} (oa : OracleComp (sha2SubSpec vp) α)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (simulateQ (sha2TImpl vp extra) oa).run p = (fun y => (y.1.1, (y.1.2, y.2))) <$>
      (simulateQ (sha2ExtSpec vp).romImpl ((simulateQ (sha2SimImpl vp extra) oa).run p.1)).run
        p.2 := by
  rw [sha2TImpl, simulateQ_flattenStateT_run, ← QueryImpl.simulateQ_mapStateTBase_run]
  simp only [bind_pure_comp]

/-- The deferred world's run in the random oracle model, read off the deferred handler. -/
theorem run_simulateQ_romImpl_sha2DeferImpl {α : Type} (oa : OracleComp (sha2SubSpec vp) α)
    (s : Sha2SimState vp) (E : (sha2ExtSpec vp).QueryCache) (l : List (Sha2SigQuery vp)) :
    (simulateQ (sha2ExtSpec vp).romImpl ((simulateQ (sha2DeferImpl vp) oa).run (s, l))).run E =
      (fun w => ((w.1, (w.2.1.1, w.2.2)), w.2.1.2)) <$>
        (simulateQ (sha2DTImpl vp) oa).run ((s, E), l) := by
  rw [run_simulateQ_sha2DTImpl, Functor.map_map]
  exact (id_map _).symm

/-- The extra queries of a log followed by a fixed result, in the random oracle model. -/
theorem run_simulateQ_romImpl_sha2Extras_bind_pure {β : Type} (l : List (Sha2SigQuery vp)) (b : β)
    (E : (sha2ExtSpec vp).QueryCache) :
    (simulateQ (sha2ExtSpec vp).romImpl (sha2Extras vp l >>= fun _ => pure b)).run E =
      (fun y => (b, y.2)) <$> (simulateQ (sha2ExtSpec vp).romImpl (sha2Extras vp l)).run E := by
  rw [simulateQ_bind, StateT.run_bind]
  simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp]

/-- **The bad event of the simulated world, charged to the potential.** From a good state with an
empty log, a run whose queries are those of the root `ρ` ends in a state whose sources disagree,
with potential at most `K`, with probability at most `K` less the starting potential. -/
theorem prEvent_sha2TImpl_bad_le (hS : Sha2Shape vp) {ρ : Bytes vp.params.n} {K : ℝ≥0∞}
    (hK : K ≠ ⊤) {α : Type} {oa : OracleComp (sha2SubSpec vp) α}
    (hoa : AllQueriesSatisfy oa (Sha2Allowed vp ρ)) {st : Sha2SimState vp}
    {E : (sha2ExtSpec vp).QueryCache} (hg : Sha2Good vp ρ ((st, E), [])) :
    Pr{let z ← (simulateQ (sha2TImpl vp true) oa).run (st, E)}[
      sha2Bad z.2 ∧ sha2Pot z.2.2 ≤ K] ≤ K - sha2Pot E := by
  have hdef := sha2DeferRun_evalDistEq oa st [] E
    (fun y => (pure (y.1.1, (y.1.2, y.2)) : ProbComp (α × (Sha2SimState vp ×
      (sha2ExtSpec vp).QueryCache))))
  have hL : ((simulateQ (sha2ExtSpec vp).romImpl (sha2Extras vp [] >>= fun _ =>
      (simulateQ (sha2SimImpl vp true) oa).run st)).run E >>= fun y =>
        (pure (y.1.1, (y.1.2, y.2)) : ProbComp (α × (Sha2SimState vp ×
          (sha2ExtSpec vp).QueryCache)))) = (simulateQ (sha2TImpl vp true) oa).run (st, E) := by
    rw [run_simulateQ_sha2TImpl]
    change ((simulateQ (sha2ExtSpec vp).romImpl (pure () >>= fun _ => _)).run E >>= _) = _
    rw [pure_bind, bind_pure_comp]
  rw [← hL, hdef.prEvent_eq, simulateQ_bind, StateT.run_bind,
    run_simulateQ_romImpl_sha2DeferImpl, bind_assoc, bind_map_left]
  let g : α × Sha2DState vp → ProbComp (α × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)) :=
    fun w => (simulateQ (sha2ExtSpec vp).romImpl (sha2Extras vp w.2.2 >>= fun _ =>
      pure (w.1, w.2.1.1))).run w.2.1.2 >>= fun y => pure (y.1.1, (y.1.2, y.2))
  have hgeq : ∀ w : α × Sha2DState vp, g w = (fun y => (w.1, (w.2.1.1, y.2))) <$>
      (simulateQ (sha2ExtSpec vp).romImpl (sha2Extras vp w.2.2)).run w.2.1.2 := fun w => by
    change (simulateQ (sha2ExtSpec vp).romImpl (sha2Extras vp w.2.2 >>= fun _ =>
      pure (w.1, w.2.1.1))).run w.2.1.2 >>= _ = _
    rw [run_simulateQ_romImpl_sha2Extras_bind_pure, bind_pure_comp, Functor.map_map]
  have hgmono : ∀ (w : α × Sha2DState vp), ∀ y ∈ support (g w),
      sha2Pot w.2.1.2 ≤ sha2Pot y.2.2 := fun w y hy => by
    rw [hgeq, support_map] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    exact sha2Pot_mono (le_snd_of_mem_support_romImpl_run (z := y') hy')
  have hgg : ∀ w : α × Sha2DState vp, ¬¬Sha2Good vp ρ w.2 →
      Pr{let y ← g w}[sha2Bad y.2 ∧ sha2Pot y.2.2 ≤ K] ≤ K - sha2Pot w.2.1.2 := fun w hw => by
    rw [hgeq, prEvent_map]
    exact prEvent_sha2Extras_bad_le hS hK w.2.2 (fun q hq => hq) w.2.1.2
      (Sha2Good.extraGood (not_not.1 hw))
  exact prEvent_bind_and_le_of_charged (sha2DTImpl_isChargedStep ρ) g
    (fun y => sha2Bad y.2) (fun y => sha2Pot y.2.2) K hK hgmono hgg hoa _ (not_not.2 hg)

end SLHDSA.Security
