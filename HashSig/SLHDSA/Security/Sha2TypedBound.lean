/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import HashSig.SLHDSA.Security.Sha2TypedRun
public import HashSig.SLHDSA.Security.Sha2Budget
public import HashSig.SLHDSA.Security.CoverageBound
public import HashSig.SLHDSA.Security.KeyDiscipline

/-!
# The budget of the router of the SHA-2 roles

The routed adversary `UnforgeableAdversary.route` against the three-oracle random-oracle scheme
answers each role query of an adversary over the roles by the router `sha2Router`: the simulator
of the role on top of the typed world `sha2TypedExtImpl`. This file bounds its queries and
connects its experiment to the simulated world.

* `isQueryBoundP_sha2SimRole_run_typed`: the simulator of a role makes at most one query that the
  typed world answers with a typed query (`Sha2TypedQuery`: a tweakable-hash role, a block part
  or `PRF_msg`).
* `isQueryBoundP_sha2Router_run`: a run of the router makes at most one typed query, so the
  routed adversary keeps the query budget of the adversary over the roles
  (`UnforgeableAdversary.RomQueryBound.route`).
* `fst_map_run_simulateQ_sha2TImpl_experiment`: the run of the split experiment in the simulated
  world without the signer's extra queries has, on its transcript, the law of the run of the
  three-oracle scheme against the routed adversary.
* `prEvent_sha2TImpl_experiment_strongWins_le`: hence it wins strongly at most with the bound of
  the three-oracle model, `securityBound vp.params |Y| 2 1 qh qs`
  (`strongUnforgeableAdvantage_romScheme_pure_le_securityBound`).
-/

public section

open OracleComp OracleSpec SignatureAlg
open scoped ENNReal

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}

local macro "qb_pure" : tactic =>
  `(tactic| first | exact isQueryBoundP_pure _ _ _ | (simp; done) |
    (simp; exact isQueryBoundP_pure _ _ _))

variable (vp) in
/-- A query of the oracles of the simulated world that the typed world answers with a typed
query: a tweakable-hash role, a block part, or `PRF_msg`. -/
@[expose] def Sha2TypedQuery : (unifSpec + sha2ExtSpec vp).Domain → Prop
  | .inr (.inl (.thash _ _ _)) => True
  | .inr (.inr (.inl _)) => True
  | .inr (.inr (.inr (.inr _))) => True
  | _ => False

noncomputable instance : DecidablePred (Sha2TypedQuery vp) := Classical.decPred _

/-- Any one query is at most one query of a kind. -/
theorem isQueryBoundP_query_one {ι : Type} {spec : OracleSpec ι} (p : ι → Prop) [DecidablePred p]
    (t : ι) : IsQueryBoundP (query (spec := spec) t : OracleComp spec (spec.Range t)) p 1 :=
  (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos

/-- **The simulator of a role makes at most one query that the typed world answers with a typed
query.** -/
theorem isQueryBoundP_sha2SimRole_run_typed (j : Sha2Role vp) (st : Sha2SimState vp) :
    IsQueryBoundP ((sha2SimRole vp j).run st) (Sha2TypedQuery vp) 1 := by
  have q1 : ∀ t, IsQueryBoundP (query (spec := unifSpec + sha2ExtSpec vp) t :
      OracleComp _ _) (Sha2TypedQuery vp) 1 := isQueryBoundP_query_one _
  cases j with
  | thash s k xs => exact isQueryBoundP_stateT_run_liftM (q1 _) st
  | other x => exact isQueryBoundP_stateT_run_liftM (q1 _) st
  | inner k o msg =>
      refine isQueryBoundP_stateT_run_bind (b := 0)
        (fun s => isQueryBoundP_stateT_run_liftM (q1 _) s) (fun e s => ?_) st
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs <;> qb_pure
  | outer k e =>
      simp only [sha2SimRole, StateT.run_bind, StateT.run_get, pure_bind]
      split
      · qb_pure
      · simp only [sha2SimOuterFresh, StateT.run_bind, StateT.run_get, pure_bind]
        split
        · exact isQueryBoundP_bind (m := 0) (isQueryBoundP_stateT_run_liftM (q1 _) st)
            fun _ _ => by qb_pure
        · exact isQueryBoundP_bind (m := 0) (isQueryBoundP_stateT_run_liftM (q1 _) st)
            fun _ _ => by qb_pure
  | hmsg r s rest =>
      simp only [sha2SimRole, StateT.run_bind, StateT.run_get, pure_bind]
      split
      · qb_pure
      · simp only [sha2SimHmsgFresh, StateT.run_bind, StateT.run_get, pure_bind]
        split
        · refine isQueryBoundP_bind (m := 0) ?_ fun _ _ => by qb_pure
          refine isQueryBoundP_stateT_run_bind (a := 1) (b := 0)
            (fun s => isQueryBoundP_stateT_run_liftM (q1 _) s) (fun _ s => ?_) st
          exact isQueryBoundP_stateT_run_bind (a := 0) (b := 0)
            (fun s => isQueryBoundP_stateT_run_liftM
              ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim) s) (fun _ s => by qb_pure) s
        · refine isQueryBoundP_bind (m := 0) ?_ fun _ _ => by qb_pure
          refine isQueryBoundP_stateT_run_bind (b := 0) (fun s' => isQueryBoundP_stateT_run_liftM
              (q1 _) s') (fun _ s' => ?_) st
          split_ifs <;> qb_pure

/-- A private-table query of the typed world makes no typed query. -/
theorem isQueryBoundP_sha2PrivQuery_run (t : (sha2ExtSpec vp).Domain)
    (pv : (sha2ExtSpec vp).QueryCache) :
    IsQueryBoundP ((sha2PrivQuery vp t).run pv) (fun t => t.isRight) 0 :=
  isQueryBoundP_liftM_isRight _

/-- **A run of the router on a role query makes at most one typed query.** -/
theorem isQueryBoundP_sha2Router_run (j : Sha2Role vp)
    (s : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    IsQueryBoundP ((sha2Router vp j).run s) (fun t => t.isRight) 1 := by
  have ht : ∀ {β : Type} t (f : (hashSpec (sha2Core vp)).Range t → β) pv,
      IsQueryBoundP ((liftM (f <$> typedQuery vp t) : StateT (sha2ExtSpec vp).QueryCache
        (OracleComp (unifSpec + hashSpec (sha2Core vp))) _).run pv) (fun t => t.isRight) 1 :=
    fun t f pv => isQueryBoundP_stateT_run_liftM
      ((isQueryBoundP_map_iff _ _ _).2 (isQueryBoundP_query_one _ _)) pv
  simp only [sha2Router, StateT.run_mk]
  refine (isQueryBoundP_map_iff _ _ _).2 ?_
  refine (IsQueryBoundP.simulateQ_run_of_step (isQueryBoundP_sha2SimRole_run_typed j s.1)
    (fun t htq pv => ?_) (fun t htq pv => ?_) s.2).mono (by simp)
  · rcases t with n | (j' | i | i | y)
    · exact htq.elim
    · cases j' <;> first | exact htq.elim | exact ht _ _ pv
    · simp only [sha2TypedExtImpl]
      split_ifs
      · exact ht _ _ pv
      · exact (isQueryBoundP_sha2PrivQuery_run _ pv).mono (Nat.zero_le _)
    · exact htq.elim
    · exact ht _ _ pv
  · rcases t with n | (j' | i | i | y)
    · exact isQueryBoundP_stateT_run_liftM ((isQueryBoundP_query_iff _ _ _).2 fun h => by
        simp at h) pv
    · cases j' <;> first | exact (htq trivial).elim | exact isQueryBoundP_sha2PrivQuery_run _ pv
    · exact (htq trivial).elim
    · exact isQueryBoundP_sha2PrivQuery_run _ pv
    · exact (htq trivial).elim

/-! ## The experiment -/

/-- The simulated world without the signer's extra queries has the result law of the same
simulator over the touching oracle. -/
theorem fst_map_run_simulateQ_sha2TImpl_touch {α : Type} (oa : OracleComp (sha2SubSpec vp) α)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    Prod.fst <$> (simulateQ (sha2TImpl vp false) oa).run p =ᵈ
      Prod.fst <$> (simulateQ (sha2TouchSimWorld vp) oa).run p := by
  have h1 : Prod.fst <$> (simulateQ (sha2TImpl vp false) oa).run p =
      Prod.fst <$> Prod.fst <$> (simulateQ (sha2ExtSpec vp).romImpl
        ((simulateQ (sha2SimImpl vp false) oa).run p.1)).run p.2 := by
    rw [sha2TImpl, simulateQ_flattenStateT_run, ← QueryImpl.simulateQ_mapStateTBase_run]
    simp only [bind_pure_comp, Functor.map_map]
  have h2 : Prod.fst <$> (simulateQ (sha2TouchSimWorld vp) oa).run p =
      Prod.fst <$> Prod.fst <$> (simulateQ (sha2TouchWorld vp)
        ((simulateQ (sha2SimImpl vp false) oa).run p.1)).run p.2 := by
    rw [sha2TouchSimWorld, simulateQ_flattenStateT_run, ← QueryImpl.simulateQ_mapStateTBase_run]
    simp only [bind_pure_comp, Functor.map_map]
  rw [h1, h2]
  exact ((fst_map_run_simulateQ_sha2TouchWorld _ p.2).map Prod.fst).symm

/-- The merged cache of empty tables is empty. -/
theorem sha2Merge_empty : sha2Merge vp (∅, ∅) = ∅ := by
  refine QueryCache.ext fun t => ?_
  rcases t with (_ | _ | _ | _ | _) | i | _ | _
  all_goals try rfl
  change ite _ _ _ = _
  split_ifs <;> rfl

variable {optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y}
  {pkSeedDist : ProbComp (sha2Core vp).PkSeed}

/-- **The simulated world without extras is the typed random oracle model against the routed
adversary.** The run of the split experiment in the simulated world without the signer's extra
queries has, on its transcript, the law of the run of the three-oracle random-oracle scheme
against the adversary that answers its role queries by the router `sha2Router`. -/
theorem fst_map_run_simulateQ_sha2TImpl_experiment (hB : 0 < sha2MgfBlocks vp)
    (adv : UnforgeableAdversary (sha2RoleScheme vp optRand pkSeedDist)) :
    Prod.fst <$> (simulateQ (sha2TImpl vp false) (simulateQ (sha2SubCommonImpl vp)
        (unforgeableTranscriptExperiment (sha2CommonAdv vp adv)))).run
        (Sha2SimState.init vp, ∅) =ᵈ
      Prod.fst <$> (simulateQ (hashSpec (sha2Core vp)).romImpl
        (unforgeableTranscriptExperiment
          (sigAlg := romScheme (sha2Core vp) (Equiv.refl _) optRand pkSeedDist)
          ((sha2CommonAdv vp adv).route (fun _ => sha2Router vp)
            (Sha2SimState.init vp, ∅)))).run ∅ := by
  set exp := unforgeableTranscriptExperiment (sha2CommonAdv vp adv)
  have hp : (Sha2SimState.init vp, (∅ : (sha2ExtSpec vp).QueryCache)) =
      sha2RoutedProj vp (∅, (Sha2SimState.init vp, ∅)) := by
    simp only [sha2RoutedProj, sha2Merge_empty]
  have hr := map_run_simulateQ_handlerRouterImpl_unforgeableTranscriptExperiment
    (hashSpec (sha2Core vp)).romImpl (sha2Router vp) (sha2CommonAdv vp adv) ∅
    (Sha2SimState.init vp, ∅)
  refine (fst_map_run_simulateQ_sha2TImpl_touch _ _).trans ?_
  nth_rw 1 [hp]
  rw [← hr, Functor.map_map]
  refine ((map_run_simulateQ_sha2RoutedWorld hB exp _).map Prod.fst).symm.trans ?_
  rw [Functor.map_map]
  exact EvalDistEq.rfl

/-- **The simulated world without extras wins strongly at most with the bound of the three-oracle
model.** At a fixed public seed, for address fields within the widths of the compressed `ADRSc`,
an adversary over the roles making at most `qh` role queries and `qs` signing queries wins
strongly in the run of the split experiment in the simulated world without the signer's extra
queries with probability at most `securityBound vp.params |Y| 2 1 qh qs`. -/
theorem prEvent_sha2TImpl_experiment_strongWins_le (hB : 0 < sha2MgfBlocks vp)
    (hb : ApprovedAddressBounds vp.params) {pkSeed : (sha2Core vp).PkSeed}
    (adv : UnforgeableAdversary (sha2RoleScheme vp optRand (pure pkSeed))) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    Pr{let z ← (simulateQ (sha2TImpl vp false) (simulateQ (sha2SubCommonImpl vp)
        (unforgeableTranscriptExperiment (sha2CommonAdv vp adv)))).run
        (Sha2SimState.init vp, ∅)}[z.1.strongWins = true] ≤
      securityBound vp.params (Nat.card (sha2Core vp).Y) 2 1 qh qs := by
  set B := (sha2CommonAdv vp adv).route
    (sigAlg := romScheme (sha2Core vp) (Equiv.refl _) optRand (pure pkSeed))
    (fun _ => sha2Router vp) (Sha2SimState.init vp, ∅)
  have hB' : B.RomQueryBound qh qs :=
    (UnforgeableAdversary.RomQueryBound.mapOracles_liftRawImpl hadv).route
      (fun _ j s => isQueryBoundP_sha2Router_run j s) _
  have h := (fst_map_run_simulateQ_sha2TImpl_experiment hB adv).prEvent_eq
    (fun z => z.strongWins = true)
  simp only [Functor.map_map] at h
  refine le_of_eq_of_le h ?_
  have laws : (sha2Core vp).ByteLaws := ⟨fun _ _ h => h⟩
  have hd : (sha2Core vp).KeyDiscipline vp :=
    have h := keyDiscipline_sha2Primitives vp hb
    ⟨h.keyInjective, h.canonicalAddressBounds, h.keySeparated⟩
  have hadvB := strongUnforgeableAdvantage_romScheme_pure_le_securityBound laws hd le_rfl
    (Equiv.refl _) optRand pkSeed (adv := ⟨B.main⟩) hB'
  exact (strongUnforgeableAdvantage_romScheme_eq (core := sha2Core vp) (Equiv.refl _) optRand
    (pure pkSeed) ⟨B.main⟩).symm.trans_le hadvB

end SLHDSA.Security
