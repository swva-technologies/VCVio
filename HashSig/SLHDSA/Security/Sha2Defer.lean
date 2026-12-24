/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Extra

/-!
# The extra queries of the SHA-2 simulated world, deferred

The signer of the simulated world with `extra = true` queries the oracles at strings whose
answers it discards (`sha2SigExtra`). In the random oracle model any two programs commute
(`simulateQ_romImpl_run_bind_swap`), so these queries can be made at the end instead: the deferred
world answers as the simulated world without the extra queries and keeps a log of the signer
queries (`sha2DeferImpl`), and its run followed by the extra queries of the log
(`sha2Extras`) gives the simulator's state and the final cache with the same joint law as the run
with the extra queries in place (`sha2DeferRun_evalDistEq`).

## Main definitions

* `sha2Extras`: the extra queries of a list of signer queries, in order.
* `sha2DeferImpl`: the simulated world without the extra queries, keeping a log of the signer
  queries.

## Main statements

* `sha2DeferRun_evalDistEq`: the run with the extra queries in place and the deferred run
  followed by the extra queries of its log give the same joint law.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.Security

open Concrete

variable (vp : ValidatedParams)

/-- The extra queries of a list of signer queries, in order. -/
@[expose] noncomputable def sha2Extras : List (Sha2SigQuery vp) →
    OracleComp (unifSpec + sha2ExtSpec vp) Unit
  | [] => pure ()
  | q :: l => sha2SigExtra vp q >>= fun _ => sha2Extras l

/-- **The deferred world**: the simulated world without the extra queries, which keeps in its
state the log of the signer queries. -/
@[expose] noncomputable def sha2DeferImpl :
    QueryImpl (sha2SubSpec vp)
      (StateT (Sha2SimState vp × List (Sha2SigQuery vp))
        (OracleComp (unifSpec + sha2ExtSpec vp))) where
  toFun
  | .inl n => fun p => (fun u => (u, p)) <$>
      (query (spec := unifSpec + sha2ExtSpec vp) (.inl n) :
        OracleComp (unifSpec + sha2ExtSpec vp) (Fin (n + 1)))
  | .inr (.inl q) => fun p => (fun u => (u, (p.1, p.2 ++ [q]))) <$> sha2SigBase vp q
  | .inr (.inr j) => fun p => (fun y => (y.1, (y.2, p.2))) <$> (sha2SimRole vp j).run p.1

/-- The extra queries the simulated world makes at a query: the signer's at a signer query. -/
@[expose] noncomputable def sha2StepExtra : (sha2SubSpec vp).Domain →
    OracleComp (unifSpec + sha2ExtSpec vp) Unit
  | .inr (.inl q) => sha2SigExtra vp q
  | _ => pure ()

/-- What a query adds to the log: the query itself at a signer query. -/
@[expose] def sha2StepLog : (sha2SubSpec vp).Domain → List (Sha2SigQuery vp)
  | .inr (.inl q) => [q]
  | _ => []

variable {vp}

/-- The extra queries of a log with a query appended: those of the log, then the query's. -/
theorem sha2Extras_append (l : List (Sha2SigQuery vp)) (q : Sha2SigQuery vp) :
    sha2Extras vp (l ++ [q]) = sha2Extras vp l >>= fun _ =>
      (sha2SigExtra vp q >>= fun _ => pure ()) := by
  induction l with
  | nil => simp only [List.nil_append, sha2Extras, pure_bind]
  | cons q' l ih => simp only [List.cons_append, sha2Extras, ih, bind_assoc]

/-- A step of the simulated world with the extra queries is its extra queries, then the step
without them. -/
theorem sha2SimImpl_true_run (t : (sha2SubSpec vp).Domain) (s : Sha2SimState vp) :
    (sha2SimImpl vp true t).run s =
      sha2StepExtra vp t >>= fun _ => (sha2SimImpl vp false t).run s := by
  rcases t with n | q | j
  · exact (pure_bind _ _).symm
  · change ((sha2SigExtra vp q >>= fun _ => sha2SigBase vp q) >>= fun a => pure (a, s)) =
      sha2SigExtra vp q >>= fun _ =>
        ((pure () >>= fun _ => sha2SigBase vp q) >>= fun a => pure (a, s))
    simp only [bind_assoc, pure_bind]
  · exact (pure_bind _ _).symm

/-- A step of the deferred world is the step of the simulated world without the extra queries,
with the query logged. -/
theorem sha2DeferImpl_run (t : (sha2SubSpec vp).Domain) (p : Sha2SimState vp ×
    List (Sha2SigQuery vp)) :
    (sha2DeferImpl vp t).run p = (fun y => (y.1, (y.2, p.2 ++ sha2StepLog vp t))) <$>
      (sha2SimImpl vp false t).run p.1 := by
  rcases t with n | q | j
  · change (fun u => (u, p)) <$> _ = (fun y => (y.1, (y.2, p.2 ++ []))) <$>
      ((query (spec := unifSpec + sha2ExtSpec vp) (.inl n) :
        OracleComp (unifSpec + sha2ExtSpec vp) (Fin (n + 1))) >>= fun a => pure (a, p.1))
    simp only [List.append_nil, bind_pure_comp, Functor.map_map]
  · change (fun u => (u, (p.1, p.2 ++ [q]))) <$> sha2SigBase vp q =
      (fun y => (y.1, (y.2, p.2 ++ [q]))) <$>
        ((pure () >>= fun _ => sha2SigBase vp q) >>= fun a => pure (a, p.1))
    simp only [pure_bind, bind_pure_comp, Functor.map_map]
  · change _ = (fun y => (y.1, (y.2, p.2 ++ []))) <$> (sha2SimRole vp j).run p.1
    simp only [List.append_nil]
    rfl

/-- The extra queries of a log with a step's queries logged. -/
theorem sha2Extras_append_stepLog (l : List (Sha2SigQuery vp)) (t : (sha2SubSpec vp).Domain) :
    sha2Extras vp (l ++ sha2StepLog vp t) = sha2Extras vp l >>= fun _ =>
      (sha2StepExtra vp t >>= fun _ => pure ()) := by
  rcases t with n | q | j
  · simp only [sha2StepLog, sha2StepExtra, List.append_nil, pure_bind, bind_pure_unit]
  · exact sha2Extras_append l q
  · simp only [sha2StepLog, sha2StepExtra, List.append_nil, pure_bind, bind_pure_unit]

/-- A program whose result is discarded commutes, in the random oracle model, with a program and
its continuation. -/
theorem simulateQ_romImpl_bind_swap_unit {β γ δ : Type}
    (Z : OracleComp (unifSpec + sha2ExtSpec vp) Unit) (X : OracleComp (unifSpec + sha2ExtSpec vp) β)
    (K : β → OracleComp (unifSpec + sha2ExtSpec vp) γ)
    (E : (sha2ExtSpec vp).QueryCache) (F : γ × (sha2ExtSpec vp).QueryCache → ProbComp δ) :
    ((simulateQ (sha2ExtSpec vp).romImpl (Z >>= fun _ => X >>= K)).run E >>= F) =ᵈ
      ((simulateQ (sha2ExtSpec vp).romImpl (X >>= fun b => Z >>= fun _ => K b)).run E >>= F) := by
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  exact simulateQ_romImpl_run_bind_swap X Z E fun x _ c =>
    (simulateQ (sha2ExtSpec vp).romImpl (K x)).run c >>= F

/-- **Deferring the extra queries.** Running the simulated world with the extra queries in place,
after the extra queries of a log `l`, gives the result, the simulator's state and the final cache
with the same joint law as the deferred world from the log `l`, followed by the extra queries of
its final log. -/
theorem sha2DeferRun_evalDistEq {α γ : Type} (oa : OracleComp (sha2SubSpec vp) α)
    (s : Sha2SimState vp) (l : List (Sha2SigQuery vp)) (E : (sha2ExtSpec vp).QueryCache)
    (F : (α × Sha2SimState vp) × (sha2ExtSpec vp).QueryCache → ProbComp γ) :
    ((simulateQ (sha2ExtSpec vp).romImpl (sha2Extras vp l >>= fun _ =>
        (simulateQ (sha2SimImpl vp true) oa).run s)).run E >>= F) =ᵈ
      ((simulateQ (sha2ExtSpec vp).romImpl ((simulateQ (sha2DeferImpl vp) oa).run (s, l) >>=
        fun z => sha2Extras vp z.2.2 >>= fun _ => pure (z.1, z.2.1))).run E >>= F) := by
  -- Induct on `oa`: at each step the extra queries done so far commute past the step without
  -- extra queries.
  induction oa using OracleComp.inductionOn generalizing s l E with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact EvalDistEq.rfl
  | query_bind t k ih =>
    have e₁ : (simulateQ (sha2SimImpl vp true)
        (liftM (OracleSpec.query t) >>= k : OracleComp (sha2SubSpec vp) α)).run s =
        (sha2SimImpl vp true t).run s >>= fun p =>
          (simulateQ (sha2SimImpl vp true) (k p.1)).run p.2 := by
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have e₂ : (simulateQ (sha2DeferImpl vp)
        (liftM (OracleSpec.query t) >>= k : OracleComp (sha2SubSpec vp) α)).run (s, l) =
        (sha2DeferImpl vp t).run (s, l) >>= fun p =>
          (simulateQ (sha2DeferImpl vp) (k p.1)).run p.2 := by
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [e₁, e₂, sha2SimImpl_true_run, sha2DeferImpl_run]
    refine EvalDistEq.trans (my := (simulateQ (sha2ExtSpec vp).romImpl
      ((sha2SimImpl vp false t).run s >>= fun p =>
        sha2Extras vp (l ++ sha2StepLog vp t) >>= fun _ =>
          (simulateQ (sha2SimImpl vp true) (k p.1)).run p.2)).run E >>= F) ?_ ?_
    · -- The extra queries so far commute past the step without extra queries.
      rw [sha2Extras_append_stepLog]
      simp only [bind_assoc, pure_bind]
      have h := simulateQ_romImpl_bind_swap_unit (vp := vp)
        (sha2Extras vp l >>= fun _ => sha2StepExtra vp t) ((sha2SimImpl vp false t).run s)
        (fun p => (simulateQ (sha2SimImpl vp true) (k p.1)).run p.2) E F
      simp only [bind_assoc] at h
      exact h
    · -- The continuation of the deferred world, by induction.
      rw [bind_map_left]
      simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
      refine EvalDistEq.bind_right _ fun w => ?_
      have h := ih w.1.1 w.1.2 (l ++ sha2StepLog vp t) w.2
      simp only [simulateQ_bind, StateT.run_bind, bind_assoc] at h
      exact h

end SLHDSA.Security
