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

/-! ## Key generation -/

/-- The result of a simulated run is a possible result of the program. -/
theorem fst_mem_support_of_mem_support_run_simulateQ {ι σ α : Type} {spec : OracleSpec ι}
    {impl : QueryImpl spec (StateT σ ProbComp)} {oa : OracleComp spec α} {s : σ} {z : α × σ}
    (hz : z ∈ support ((simulateQ impl oa).run s)) : z.1 ∈ support oa := by
  induction oa using OracleComp.inductionOn generalizing s z with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact (mem_support_pure_iff _ _).2 rfl
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
    obtain ⟨w, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    exact (mem_support_bind_iff _ _ _).2 ⟨w.1, by simp, ih w.1 hz⟩

variable (vp) in
/-- A query of key generation: a uniform draw or a signer's tweakable hash. -/
@[expose] def Sha2KeygenQuery : (sha2SubSpec vp).Domain → Prop
  | .inl _ => True
  | .inr (.inl (.thash ..)) => True
  | _ => False

variable (vp) in
/-- **A state before any digest**: the simulator's initial state, and no answer in the cache but
uncounted role answers. -/
structure Sha2Fresh (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) : Prop where
  /-- The simulator's initial state. -/
  init : p.1 = Sha2SimState.init vp
  /-- No answer at a counted role. -/
  cnt : ∀ j, Sha2Role.Counted vp j → p.2 (.inl j) = none
  /-- No part of an MGF1 block. -/
  bl : ∀ i, p.2 (.inr (.inl i)) = none
  /-- No rest of an MGF1 block. -/
  tl : ∀ i, p.2 (.inr (.inr (.inl i))) = none
  /-- No `PRF_msg` value. -/
  pr : ∀ y, p.2 (.inr (.inr (.inr y))) = none

/-- The initial state is before any digest. -/
theorem sha2Fresh_init : Sha2Fresh vp (Sha2SimState.init vp, ∅) :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **A state before any digest is good** at every root, with an empty log. -/
theorem Sha2Fresh.good {st : Sha2SimState vp} {E : (sha2ExtSpec vp).QueryCache}
    (h : Sha2Fresh vp (st, E)) (ρ : Bytes vp.params.n) : Sha2Good vp ρ ((st, E), []) := by
  obtain ⟨hst, hcnt, hbl, htl, hpr⟩ := h
  change st = Sha2SimState.init vp at hst
  subst hst
  have hmemo : ∀ j, (Sha2SimState.init vp).memo j = none := fun _ => rfl
  have hsrc : ∀ j v, Sha2Src (Sha2SimState.init vp, E) j v → E (.inl j) = some v := by
    rintro j v (h | h | h | h)
    · exact h
    · rw [hmemo] at h
      cases h
    · revert h
      cases j with
      | hmsg r s rest =>
          intro h
          obtain ⟨x, c, d, a, b, -, -, -, -, -, h, -⟩ := h
          change E (.inr (.inl (x, c))) = _ at h
          rw [hbl] at h
          cases h
      | _ => exact fun h => h.elim
    · revert h
      cases j with
      | outer k e =>
          intro h
          obtain ⟨o, msg, -, h⟩ := h
          rw [hpr] at h
          cases h
      | _ => exact fun h => h.elim
  have hh : ∀ r s rest, E (.inl (.hmsg r s rest)) = none := fun _ _ _ => hcnt _ trivial
  have hi : ∀ k o msg, E (.inl (.inner k o msg)) = none := fun _ _ _ => hcnt _ trivial
  have ho : ∀ k e, E (.inl (.outer k e)) = none := fun _ _ => hcnt _ trivial
  have hinv : Sha2DefInv (Sha2SimState.init vp, E) := by
    refine ⟨fun _ _ _ _ h => ?_, fun _ _ _ _ h => ?_, fun i h => ?_,
      fun i h => ?_, fun j v h => ?_, fun _ _ _ => rfl, fun r s rest v h => ?_,
      fun k o msg e h => ?_⟩
    · cases h
    · cases h
    · change (E (.inr (.inr (.inl i)))).isSome at h
      rw [htl] at h
      cases h
    · change (E (.inr (.inr (.inl i)))).isSome at h
      rw [htl] at h
      cases h
    · rw [hmemo] at h
      cases h
    · change E _ = _ at h
      rw [hh] at h
      cases h
    · change E _ = _ at h
      rw [hi] at h
      cases h
  refine ⟨?_, hinv, ?_, fun q hq => by cases hq⟩
  · rintro ⟨j, v, v', hv, hv', hne⟩
    have h₁ := hsrc j v hv
    rw [hsrc j v' hv'] at h₁
    exact hne (Option.some.inj h₁).symm
  · rintro (⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩)
    · rw [hh] at h
      cases h
    · change E (.inl (.hmsg _ _ _)) = _ at h
      rw [hh] at h
      cases h
    · rw [hi] at h
      cases h
    · rw [hi] at h
      cases h
    · rw [hh] at h
      cases h

/-- A step of key generation keeps a state before any digest. -/
theorem sha2Fresh_step (t : (sha2SubSpec vp).Domain) (ht : Sha2KeygenQuery vp t)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) (hp : Sha2Fresh vp p)
    (z : (sha2SubSpec vp).Range t × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache))
    (hz : z ∈ support ((sha2TImpl vp true t).run p)) : Sha2Fresh vp z.2 := by
  rcases t with n | q | j
  · rw [sha2TImpl_unif_state hz]
    exact hp
  · cases q with
    | thash s' k xs =>
        rw [sha2TImpl_run_sig_thash] at hz
        obtain ⟨u, h⟩ := mem_support_map_randomOracle_run_cases
          (fun u E' => (id u, (p.1, E'))) hz
        rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
          refine ⟨hp.init, fun j hj => ?_, fun i => ?_, fun i => ?_, fun y' => ?_⟩
        all_goals first
          | exact hp.cnt j hj
          | exact hp.bl i
          | exact hp.tl i
          | exact hp.pr y'
          | rw [QueryCache.cacheQuery_of_ne _ _ (by
              intro h
              cases h
              simp [Sha2Role.Counted] at hj)]
            exact hp.cnt j hj
    | _ => exact ht.elim
  · exact ht.elim

/-- **The bad event of the simulated world after key generation.** A run of key generation `A`,
whose queries are uniform draws and the signer's tweakable hashes, followed by a program `B b`
whose queries are those of the root `ρ b` of its result, ends from the initial state in a state
whose sources disagree, with potential at most `K`, with probability at most `K`. -/
theorem prEvent_sha2TImpl_bind_bad_le (hS : Sha2Shape vp) {K : ℝ≥0∞} (hK : K ≠ ⊤) {β α : Type}
    {A : OracleComp (sha2SubSpec vp) β} {B : β → OracleComp (sha2SubSpec vp) α}
    (ρ : β → Bytes vp.params.n) (hA : AllQueriesSatisfy A (Sha2KeygenQuery vp))
    (hB : ∀ b ∈ support A, AllQueriesSatisfy (B b) (Sha2Allowed vp (ρ b))) :
    Pr{let z ← (simulateQ (sha2TImpl vp true) (A >>= B)).run (Sha2SimState.init vp, ∅)}[
      sha2Bad z.2 ∧ sha2Pot z.2.2 ≤ K] ≤ K := by
  rw [simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun y hy => ?_
  have hf : Sha2Fresh vp y.2 :=
    hA.holds_of_mem_support_run_simulateQ (Sha2Fresh vp) sha2Fresh_step sha2Fresh_init hy
  exact (prEvent_sha2TImpl_bad_le hS hK (hB y.1 (fst_mem_support_of_mem_support_run_simulateQ hy))
    (Sha2Fresh.good hf (ρ y.1))).trans tsub_le_self

end SLHDSA.Security
