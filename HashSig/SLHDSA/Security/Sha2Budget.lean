/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import HashSig.SLHDSA.Security.Sha2BadBound

/-!
# The budget of the SHA-2 simulated world

The potential `sha2Pot` of the simulated world counts the answers of the role oracle at counted
roles (`hmsg`, inner and outer strings) and at `hmsg` roles. For a set of roles `R` containing no
tweakable-hash role, each step of the simulated world with the signer's extra queries
(`sha2TImpl true`) adds at most one answer at a role of `R`, and only at a query of the split
interface satisfying `Sha2SubRoleQuery R`: a role query at a role of `R`, or a signer query whose
digest or inner string is in `R`. A run of a program making at most `n` such queries therefore adds
at most `n` answers at roles of `R`.

## Main statements

* `sha2RoleSet_encard_le_of_mem_support_run_simulateQ_romImpl`: the lazy oracles add one answer
  per role query.
* `isQueryBoundP_sha2SimImpl_run`: a step of the simulator queries at most one role of `R`.
* `sha2RoleSet_encard_le_of_mem_support_run_simulateQ_sha2TImpl`: the simulated world adds one
  answer per query satisfying `Sha2SubRoleQuery R`.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}

/-! ## Query budgets of stateful programs -/

section StateBound

variable {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p] {σ : Type}

/-- A bound on both parts of a stateful program bounds their composition. -/
theorem isQueryBoundP_stateT_run_bind {α β : Type} {mx : StateT σ (OracleComp spec) α}
    {my : α → StateT σ (OracleComp spec) β} {a b : ℕ}
    (hx : ∀ s, IsQueryBoundP (mx.run s) p a) (hy : ∀ x s, IsQueryBoundP ((my x).run s) p b)
    (s : σ) : IsQueryBoundP ((mx >>= my).run s) p (a + b) := by
  rw [StateT.run_bind]
  exact isQueryBoundP_bind (hx s) fun z _ => hy z.1 z.2

/-- A lifted program keeps its bound. -/
theorem isQueryBoundP_stateT_run_liftM {α : Type} {oa : OracleComp spec α} {n : ℕ}
    (h : IsQueryBoundP oa p n) (s : σ) :
    IsQueryBoundP ((liftM oa : StateT σ (OracleComp spec) α).run s) p n := by
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift]
  exact (isQueryBoundP_bind h fun _ _ => isQueryBoundP_pure p _ 0).mono (by omega)

/-- A program that only reads or writes its state makes no query. -/
theorem isQueryBoundP_stateT_run_of_eq_pure {α : Type} {mx : StateT σ (OracleComp spec) α}
    (f : σ → α × σ) (h : ∀ s, mx.run s = pure (f s)) (s : σ) :
    IsQueryBoundP (mx.run s) p 0 := by
  rw [h]
  exact isQueryBoundP_pure p _ 0

end StateBound

/-! ## Role queries of the lazy oracles -/

local macro "qb_pure" : tactic =>
  `(tactic| first | exact isQueryBoundP_pure _ _ _ | (simp; done) |
    (simp; exact isQueryBoundP_pure _ _ _))

variable (vp) in
/-- A query of the lazy oracles at a role satisfying `R`. -/
@[expose] def Sha2RoleQuery (R : Sha2Role vp → Prop) : (unifSpec + sha2ExtSpec vp).Domain → Prop
  | .inr (.inl j) => R j
  | _ => False

noncomputable instance (R : Sha2Role vp → Prop) : DecidablePred (Sha2RoleQuery vp R) :=
  Classical.decPred _

noncomputable instance (R : Sha2Role vp → Prop) : DecidablePred R := Classical.decPred _

variable (vp) in
/-- The roles satisfying `R` at which the role oracle holds an answer. -/
@[expose] def sha2RoleSet (R : Sha2Role vp → Prop) (E : (sha2ExtSpec vp).QueryCache) :
    Set (Sha2Role vp) :=
  {j | R j ∧ (E (.inl j)).isSome}

/-- A query of the lazy oracles adds at most its role to the roles holding an answer. -/
theorem sha2RoleSet_encard_le_of_mem_support_romImpl (R : Sha2Role vp → Prop)
    (t : (unifSpec + sha2ExtSpec vp).Domain) (E : (sha2ExtSpec vp).QueryCache)
    (w : (unifSpec + sha2ExtSpec vp).Range t × (sha2ExtSpec vp).QueryCache)
    (hw : w ∈ support (((sha2ExtSpec vp).romImpl t).run E)) :
    (sha2RoleSet vp R w.2).encard ≤ (sha2RoleSet vp R E).encard +
      if Sha2RoleQuery vp R t then 1 else 0 := by
  have hne : ∀ (t : (sha2ExtSpec vp).Domain) u, (∀ j, t = .inl j → ¬R j) →
      sha2RoleSet vp R (E.cacheQuery t u) = sha2RoleSet vp R E := fun t u ht => by
    ext j
    simp only [sha2RoleSet, Set.mem_ofPred_eq]
    refine and_congr_right fun hj => ?_
    rw [QueryCache.cacheQuery_of_ne _ _ fun h => ht j h.symm hj]
  rcases t with n | t
  · rw [unifFwdImpl.snd_eq_of_mem_support_run n E hw]
    exact le_self_add
  · rcases mem_support_randomOracle_run_cases hw with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]
      exact le_self_add
    · rw [h]
      rcases t with j | t
      · by_cases hj : R j
        · have hsub : sha2RoleSet vp R (E.cacheQuery (.inl j) w.1) ⊆
              insert j (sha2RoleSet vp R E) := by
            intro j' hj'
            by_cases h' : j' = j
            · exact .inl h'
            · refine .inr ⟨hj'.1, ?_⟩
              have := hj'.2
              rwa [QueryCache.cacheQuery_of_ne _ _ fun h => h' (by cases h; rfl)] at this
          have hq : Sha2RoleQuery vp R (.inr (.inl j)) := hj
          simp only [hq, ↓reduceIte]
          exact (Set.encard_le_encard hsub).trans (Set.encard_insert_le _ _)
        · rw [hne _ _ fun j' h => by cases h; exact hj]
          exact le_self_add
      · rw [hne _ _ fun j h => by cases h]
        exact le_self_add

/-- **The lazy oracles add one answer per role query.** -/
theorem sha2RoleSet_encard_le_of_mem_support_run_simulateQ_romImpl (R : Sha2Role vp → Prop)
    {α : Type} {oa : OracleComp (unifSpec + sha2ExtSpec vp) α} {n : ℕ}
    (h : IsQueryBoundP oa (Sha2RoleQuery vp R) n)
    {E : (sha2ExtSpec vp).QueryCache} {z : α × (sha2ExtSpec vp).QueryCache}
    (hz : z ∈ support ((simulateQ (sha2ExtSpec vp).romImpl oa).run E)) :
    (sha2RoleSet vp R z.2).encard ≤ (sha2RoleSet vp R E).encard + n :=
  h.resource_le_add_of_mem_support_run_simulateQ (fun E => (sha2RoleSet vp R E).encard)
    (sha2RoleSet_encard_le_of_mem_support_romImpl R) hz

/-! ## Role queries of the simulator -/

/-- A role query is a role query at its role. -/
theorem isQueryBoundP_extRole (R : Sha2Role vp → Prop) (j : Sha2Role vp) :
    IsQueryBoundP (extRole vp j) (Sha2RoleQuery vp R) (if R j then 1 else 0) :=
  (isQueryBoundP_query_iff _ _ _).2 fun h => by
    have hj : R j := h
    simp [hj]

/-- **The simulator of a role queries at most that role.** -/
theorem isQueryBoundP_sha2SimRole_run (R : Sha2Role vp → Prop) (j : Sha2Role vp)
    (st : Sha2SimState vp) :
    IsQueryBoundP ((sha2SimRole vp j).run st) (Sha2RoleQuery vp R) (if R j then 1 else 0) := by
  cases j with
  | thash s k xs => exact isQueryBoundP_stateT_run_liftM (isQueryBoundP_extRole R _) st
  | other x => exact isQueryBoundP_stateT_run_liftM (isQueryBoundP_extRole R _) st
  | inner k o msg =>
      refine isQueryBoundP_stateT_run_bind (b := 0)
        (fun s => isQueryBoundP_stateT_run_liftM (isQueryBoundP_extRole R _) s)
        (fun e s => ?_) st
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs <;> qb_pure
  | outer k e =>
      simp only [sha2SimRole, StateT.run_bind, StateT.run_get, pure_bind]
      split
      · qb_pure
      · simp only [sha2SimOuterFresh, StateT.run_bind, StateT.run_get, pure_bind]
        split
        · exact (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_stateT_run_liftM
            ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim) st) fun _ _ => by qb_pure).mono
            (Nat.zero_le _)
        · exact isQueryBoundP_bind (m := 0) (isQueryBoundP_stateT_run_liftM
            (isQueryBoundP_extRole R (.outer k e)) st) fun _ _ => by qb_pure
  | hmsg r s rest =>
      simp only [sha2SimRole, StateT.run_bind, StateT.run_get, pure_bind]
      split
      · qb_pure
      · simp only [sha2SimHmsgFresh, StateT.run_bind, StateT.run_get, pure_bind]
        split
        · refine (isQueryBoundP_bind (n := 0) (m := 0) ?_ fun _ _ => by qb_pure).mono
            (Nat.zero_le _)
          refine isQueryBoundP_stateT_run_bind (a := 0) (b := 0)
            (fun s => isQueryBoundP_stateT_run_liftM
              ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim) s) (fun _ s => ?_) st
          exact isQueryBoundP_stateT_run_bind (a := 0) (b := 0)
            (fun s => isQueryBoundP_stateT_run_liftM
              ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim) s) (fun _ s => by qb_pure) s
        · refine isQueryBoundP_bind (m := 0) ?_ fun _ _ => by qb_pure
          refine isQueryBoundP_stateT_run_bind (b := 0) (fun s' => isQueryBoundP_stateT_run_liftM
              (isQueryBoundP_extRole R (.hmsg r s rest)) s') (fun _ s' => ?_) st
          split_ifs <;> qb_pure

variable (vp) in
/-- A query of the split interface whose step in the simulated world with the signer's extra
queries queries a role satisfying `R`, other than a tweakable hash: a role query at such a role,
or a signer query whose digest or inner string satisfies `R`. -/
@[expose] def Sha2SubRoleQuery (R : Sha2Role vp → Prop) : (sha2SubSpec vp).Domain → Prop
  | .inr (.inr j) => R j
  | .inr (.inl (.dig x)) => R (sha2DigRole vp x)
  | .inr (.inl (.blk x _ _)) => R (sha2DigRole vp x)
  | .inr (.inl (.inner y)) => R (.inner y.skPrf y.optRand y.msg)
  | .inr (.inl (.outer y)) => R (.inner y.skPrf y.optRand y.msg)
  | _ => False

noncomputable instance (R : Sha2Role vp → Prop) : DecidablePred (Sha2SubRoleQuery vp R) :=
  Classical.decPred _

/-- A query of a block part, a block rest or `PRF_msg` is no role query. -/
private theorem isQueryBoundP_query_inr_inr (R : Sha2Role vp → Prop)
    (t : sha2BlSpec vp + (sha2TlSpec vp + sha2PrSpec vp) |>.Domain) :
    IsQueryBoundP (query (spec := unifSpec + sha2ExtSpec vp) (.inr (.inr t)) :
      OracleComp (unifSpec + sha2ExtSpec vp) _) (Sha2RoleQuery vp R) 0 :=
  (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim

/-- The signer's extra queries query at most the role of their digest or inner string. -/
theorem isQueryBoundP_sha2SigExtra (R : Sha2Role vp → Prop) (q : Sha2SigQuery vp) :
    IsQueryBoundP (sha2SigExtra vp q) (Sha2RoleQuery vp R)
      (if Sha2SubRoleQuery vp R (.inr (.inl q)) then 1 else 0) := by
  cases q with
  | thash s k xs => exact isQueryBoundP_pure _ _ _
  | dig x =>
      exact isQueryBoundP_bind (m := 0) (isQueryBoundP_extRole R _) fun _ _ =>
        isQueryBoundP_pure _ _ _
  | blk x c hc =>
      exact isQueryBoundP_bind (m := 0) (isQueryBoundP_extRole R _) fun _ _ =>
        isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_query_inr_inr R _) fun _ _ =>
          isQueryBoundP_pure _ _ _
  | inner y =>
      exact isQueryBoundP_bind (m := 0) (isQueryBoundP_extRole R _) fun _ _ =>
        isQueryBoundP_pure _ _ _
  | outer y =>
      exact isQueryBoundP_bind (m := 0) (isQueryBoundP_extRole R _) fun _ _ =>
        isQueryBoundP_pure _ _ _

/-- The signer's queries proper query no role satisfying `R` when no tweakable-hash role does. -/
theorem isQueryBoundP_sha2SigBase (R : Sha2Role vp → Prop) (hR : ∀ s k xs, ¬R (.thash s k xs))
    (q : Sha2SigQuery vp) : IsQueryBoundP (sha2SigBase vp q) (Sha2RoleQuery vp R) 0 := by
  cases q with
  | thash s k xs => exact (isQueryBoundP_query_iff _ _ _).2 fun h => (hR s k xs h).elim
  | dig x => exact isQueryBoundP_pure _ _ _
  | blk x c hc => exact isQueryBoundP_query_inr_inr R _
  | inner y => exact isQueryBoundP_pure _ _ _
  | outer y => exact isQueryBoundP_query_inr_inr R _

/-- **A step of the simulator queries at most one role satisfying `R`**, and only at a query of
the split interface satisfying `Sha2SubRoleQuery R`, when no tweakable-hash role satisfies `R`. -/
theorem isQueryBoundP_sha2SimImpl_run (R : Sha2Role vp → Prop) (hR : ∀ s k xs, ¬R (.thash s k xs))
    (t : (sha2SubSpec vp).Domain) (st : Sha2SimState vp) :
    IsQueryBoundP ((sha2SimImpl vp true t).run st) (Sha2RoleQuery vp R)
      (if Sha2SubRoleQuery vp R t then 1 else 0) := by
  rcases t with n | q | j
  · exact (isQueryBoundP_stateT_run_liftM
      ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim) st).mono (Nat.zero_le _)
  · exact isQueryBoundP_stateT_run_liftM ((isQueryBoundP_bind (m := 0)
      (isQueryBoundP_sha2SigExtra R q) fun _ _ => isQueryBoundP_sha2SigBase R hR q).mono
      le_rfl) st
  · exact isQueryBoundP_sha2SimRole_run R j st

/-- **The simulated world adds one answer per role query of the split interface.** From any
state, a run of a program making at most `n` queries satisfying `Sha2SubRoleQuery R` adds at most
`n` roles satisfying `R` to those holding an answer, when no tweakable-hash role satisfies `R`. -/
theorem sha2RoleSet_encard_le_of_mem_support_run_simulateQ_sha2TImpl (R : Sha2Role vp → Prop)
    (hR : ∀ s k xs, ¬R (.thash s k xs)) {α : Type} {oa : OracleComp (sha2SubSpec vp) α} {n : ℕ}
    (h : IsQueryBoundP oa (Sha2SubRoleQuery vp R) n)
    {p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache}
    {z : α × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)}
    (hz : z ∈ support ((simulateQ (sha2TImpl vp true) oa).run p)) :
    (sha2RoleSet vp R z.2.2).encard ≤ (sha2RoleSet vp R p.2).encard + n := by
  refine h.resource_le_add_of_mem_support_run_simulateQ (fun p => (sha2RoleSet vp R p.2).encard)
    (fun t p w hw => ?_) hz
  rw [sha2TImpl_run, support_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  refine (sha2RoleSet_encard_le_of_mem_support_run_simulateQ_romImpl R
    (isQueryBoundP_sha2SimImpl_run R hR t p.1) hy).trans (le_of_eq ?_)
  split_ifs <;> simp

end SLHDSA.Security
