/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Dominated
public import VCVio.OracleComp.QueryTracking.RandomOracle.Commute

/-!
# Discarded queries in the simulated world of the SHA-2 roles

In the random oracle model, a computation whose result is discarded leaves the result of what
follows unchanged in distribution: its queries to the lazy random oracle commute past the rest of
the run (`randomOracle.evalDist_run_bind_run_swap`) and are then forgotten. So the queries that the
signer adds in the simulated world with `extra = true` do not change the law of the results.

## Main statements

* `fst_map_run_simulateQ_romImpl_bind_discard`: a discarded computation before a program in the
  random oracle model leaves the law of its result unchanged.
* `fst_map_run_simulateQ_sha2TImpl_extra`: the simulated world with and without the extra queries
  gives results with the same law.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.Security

section Discard

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

/-- A query to the lazy random oracle whose answer is discarded, before a program in the random
oracle model, leaves the law of the program's result unchanged. -/
theorem fst_map_randomOracle_run_bind_romImpl {α : Type} (t : ι)
    (X : OracleComp (unifSpec + spec) α) (E : spec.QueryCache) :
    (Prod.fst <$> ((spec.randomOracle t).run E >>= fun y =>
        (simulateQ spec.romImpl X).run y.2)) =ᵈ
      Prod.fst <$> (simulateQ spec.romImpl X).run E := by
  -- Induct on the program: a uniform query commutes with the oracle query, an oracle query
  -- commutes with it by `randomOracle.evalDist_run_bind_run_swap`.
  induction X using OracleComp.inductionOn generalizing E with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, map_bind, map_pure]
    exact OracleComp.EvalDistEq.bind_const _ _
  | query_bind u k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases u with n | t'
    · simp only [roSim.run_apply_inl, bind_map_left]
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind_right _ fun v => by
        simpa only [map_bind] using ih v E
    · let _ : MeasurableSpace α := ⊤
      refine (_root_.EvalDistEq.of_evalDist_eq (randomOracle.evalDist_run_bind_run_swap t t' E
        fun _ u' c => Prod.fst <$> (simulateQ spec.romImpl (k u')).run c)).trans ?_
      exact EvalDistEq.bind_right _ fun z => by
        simpa only [map_bind] using ih z.1 z.2

/-- Two queries in the random oracle model commute: their answers and the final cache have the same
joint law in either order. -/
theorem romImpl_run_bind_run_swap {γ : Type} (t u : (unifSpec + spec).Domain)
    (E : spec.QueryCache)
    (g : (unifSpec + spec).Range t → (unifSpec + spec).Range u → spec.QueryCache → ProbComp γ) :
    ((spec.romImpl t).run E >>= fun z =>
        (spec.romImpl u).run z.2 >>= fun y => g z.1 y.1 y.2) =ᵈ
      ((spec.romImpl u).run E >>= fun y =>
        (spec.romImpl t).run y.2 >>= fun z => g z.1 y.1 z.2) := by
  -- A uniform draw leaves the cache alone and commutes with everything; two oracle queries
  -- commute by `randomOracle.evalDist_run_bind_run_swap`.
  rcases t with n | t <;> rcases u with n' | u
  · simp only [roSim.run_apply_inl, bind_map_left]
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  · simp only [roSim.run_apply_inl, bind_map_left]
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  · simp only [roSim.run_apply_inl, bind_map_left]
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  · let _ : MeasurableSpace γ := ⊤
    exact _root_.EvalDistEq.of_evalDist_eq (randomOracle.evalDist_run_bind_run_swap t u E g)

/-- A query in the random oracle model commutes with a program run against the same oracle. -/
theorem romImpl_run_bind_simulateQ_run_swap {α γ : Type} (t : (unifSpec + spec).Domain)
    (X : OracleComp (unifSpec + spec) α) (E : spec.QueryCache)
    (f : (unifSpec + spec).Range t → α → spec.QueryCache → ProbComp γ) :
    ((spec.romImpl t).run E >>= fun z =>
        (simulateQ spec.romImpl X).run z.2 >>= fun w => f z.1 w.1 w.2) =ᵈ
      ((simulateQ spec.romImpl X).run E >>= fun w =>
        (spec.romImpl t).run w.2 >>= fun z => f z.1 w.1 z.2) := by
  induction X using OracleComp.inductionOn generalizing E with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact EvalDistEq.rfl
  | query_bind u k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    refine (romImpl_run_bind_run_swap t u E fun a b c =>
      (simulateQ spec.romImpl (k b)).run c >>= fun w => f a w.1 w.2).trans ?_
    exact EvalDistEq.bind_right _ fun y => ih y.1 y.2

/-- **Two programs run against the same random oracle commute**: their results and the final cache
have the same joint law in either order. -/
theorem simulateQ_romImpl_run_bind_swap {α β γ : Type} (X : OracleComp (unifSpec + spec) α)
    (Y : OracleComp (unifSpec + spec) β) (E : spec.QueryCache)
    (f : α → β → spec.QueryCache → ProbComp γ) :
    ((simulateQ spec.romImpl Y).run E >>= fun y =>
        (simulateQ spec.romImpl X).run y.2 >>= fun x => f x.1 y.1 x.2) =ᵈ
      ((simulateQ spec.romImpl X).run E >>= fun x =>
        (simulateQ spec.romImpl Y).run x.2 >>= fun y => f x.1 y.1 y.2) := by
  induction Y using OracleComp.inductionOn generalizing E with
  | pure b =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact EvalDistEq.rfl
  | query_bind u k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    refine (EvalDistEq.bind_right _
      fun (y : (unifSpec + spec).Range u × spec.QueryCache) => ih y.1 y.2).trans ?_
    exact romImpl_run_bind_simulateQ_run_swap u X E fun a x c =>
      (simulateQ spec.romImpl (k a)).run c >>= fun y => f x y.1 y.2

/-- **A discarded computation in the random oracle model.** Running `Y`, discarding its result,
and then `X`, gives `X`'s result with the law it has when `X` runs alone. -/
theorem fst_map_run_simulateQ_romImpl_bind_discard {α β : Type}
    (Y : OracleComp (unifSpec + spec) β) (X : OracleComp (unifSpec + spec) α)
    (E : spec.QueryCache) :
    (Prod.fst <$> (simulateQ spec.romImpl (Y >>= fun _ => X)).run E) =ᵈ
      Prod.fst <$> (simulateQ spec.romImpl X).run E := by
  -- Induct on `Y`, removing its queries from the last one back.
  induction Y using OracleComp.inductionOn generalizing E with
  | pure b => simp only [pure_bind]; exact EvalDistEq.rfl
  | query_bind u k ih =>
    simp only [bind_assoc, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases u with n | t
    · simp only [roSim.run_apply_inl, bind_map_left]
      refine (EvalDistEq.bind_right _ fun v => ?_).trans
        (OracleComp.EvalDistEq.bind_const _ _)
      simpa only [simulateQ_bind, StateT.run_bind, map_bind] using ih v E
    · have h := fst_map_randomOracle_run_bind_romImpl (spec := spec) t X E
      rw [map_bind] at h
      refine (EvalDistEq.bind_right _ fun z => ?_).trans h
      simpa only [simulateQ_bind, StateT.run_bind, map_bind] using ih z.1 z.2

end Discard

/-! ## The extra queries of the simulated world -/

variable (vp : ValidatedParams)

/-- The simulator run with and without the signer's extra queries, in the random oracle model:
its results have the same law. -/
theorem fst_map_run_simulateQ_sha2SimImpl_extra {α : Type} (oa : OracleComp (sha2SubSpec vp) α)
    (s : Sha2SimState vp) (E : (sha2ExtSpec vp).QueryCache) :
    (Prod.fst <$> (simulateQ (sha2ExtSpec vp).romImpl
        ((simulateQ (sha2SimImpl vp true) oa).run s)).run E) =ᵈ
      Prod.fst <$> (simulateQ (sha2ExtSpec vp).romImpl
        ((simulateQ (sha2SimImpl vp false) oa).run s)).run E := by
  -- Induct on `oa`: the continuations agree in law by induction, and the steps differ only at
  -- the signer, by a discarded computation.
  induction oa using OracleComp.inductionOn generalizing s E with
  | pure a => exact EvalDistEq.rfl
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query,
      StateT.run_bind, StateT.run_bind]
    refine (?_ : _ =ᵈ Prod.fst <$> (simulateQ (sha2ExtSpec vp).romImpl
      ((sha2SimImpl vp true t).run s >>= fun p =>
        (simulateQ (sha2SimImpl vp false) (k p.1)).run p.2)).run E).trans ?_
    · simp only [simulateQ_bind, StateT.run_bind, map_bind]
      exact EvalDistEq.bind_right _ fun z => ih z.1.1 z.1.2 z.2
    rcases t with n | q | j
    · exact EvalDistEq.rfl
    · have hq : ∀ x, (sha2SimImpl vp x (.inr (.inl q))).run s =
          ((if x then sha2SigExtra vp q else pure ()) >>= fun _ => sha2SigBase vp q) >>=
            fun a => pure (a, s) := fun _ => rfl
      rw [hq true, hq false]
      simp only [ite_true, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
      exact fst_map_run_simulateQ_romImpl_bind_discard _ _ E
    · exact EvalDistEq.rfl

/-- **The extra queries do not change the simulated world's results.** The simulated world with
the signer's extra queries gives results with the same law as without them. -/
theorem fst_map_run_simulateQ_sha2TImpl_extra {α : Type} (oa : OracleComp (sha2SubSpec vp) α)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (Prod.fst <$> (simulateQ (sha2TImpl vp true) oa).run p) =ᵈ
      Prod.fst <$> (simulateQ (sha2TImpl vp false) oa).run p := by
  have h : ∀ extra, Prod.fst <$> (simulateQ (sha2TImpl vp extra) oa).run p =
      Prod.fst <$> Prod.fst <$> (simulateQ (sha2ExtSpec vp).romImpl
        ((simulateQ (sha2SimImpl vp extra) oa).run p.1)).run p.2 := fun extra => by
    rw [sha2TImpl, simulateQ_flattenStateT_run, ← QueryImpl.simulateQ_mapStateTBase_run]
    simp only [bind_pure_comp, Functor.map_map]
  rw [h, h]
  exact (fst_map_run_simulateQ_sha2SimImpl_extra vp oa p.1 p.2).map _

end SLHDSA.Security
