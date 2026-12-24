/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer

/-!
# Charging a bad event to a potential, step by step

`OracleComp.prEvent_bind_and_le_of_potential` bounds a bad predicate of a stateful run by a
potential when every step is deterministic or a single sample. The steps of the SHA-2 simulated
world draw several values. This module gives the same first-fire bound under a step condition on
the whole step: from a state where `P` fails, a step at an allowed query fires `P` with probability
at most a weight `w` that it adds to the potential `Φ` on every outcome
(`IsChargedStep`, `prEvent_bind_and_le_of_charged`).

## Main statements

* `prEvent_bind_le_add_of_not_bad`: an event after a draw is at most the probability of a bad draw
  plus a bound on the continuation from every other possible draw.
* `IsChargedStep`: the step condition.
* `prEvent_bind_and_le_of_charged`: the first-fire bound with a terminal continuation.
-/

public section

open OracleSpec OracleComp
open scoped ENNReal

namespace SLHDSA.Security

/-- An event after a draw is at most the probability that the draw is bad plus a bound on the
event after every possible draw that is not bad. -/
theorem prEvent_bind_le_add_of_not_bad {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (B : α → Prop) (E : β → Prop) (c : ℝ≥0∞)
    (h : ∀ a ∈ support mx, ¬B a → Pr{let y ← f a}[E y] ≤ c) :
    Pr{let y ← mx >>= f}[E y] ≤ Pr{let a ← mx}[B a] + c := by
  classical
  calc Pr{let y ← mx >>= f}[E y]
      ≤ Pr{let a ← mx >>= fun a => (pure a : ProbComp α)}[B a] +
          Pr{let y ← mx >>= fun a => (fun y => (a, y)) <$> f a}[¬B y.1 ∧ E y.2] := by
        refine prEvent_bind_le_add_of_forall_le_of_support mx f _ _ E B _ fun a _ => ?_
        by_cases hB : B a
        · rw [prEvent_pure]
          simp only [hB, ite_true]
          exact (prEvent_le_one _).trans le_self_add
        · rw [prEvent_map]
          exact le_add_left (le_of_eq (prEvent_congr _ _ _ fun y => ⟨fun hy => ⟨hB, hy⟩,
            fun hy => hy.2⟩))
    _ ≤ Pr{let a ← mx}[B a] + c := by
        rw [bind_pure]
        gcongr
        refine prEvent_bind_le_of_forall_le_of_support mx (fun a => (fun y => (a, y)) <$> f a) _
          fun a ha => ?_
        rw [prEvent_map]
        by_cases hB : B a
        · rw [prEvent_eq_zero_of_forall_not _ _ fun y hy => hy.1 hB]
          exact zero_le
        · exact (le_of_eq (prEvent_congr _ _ _ fun y => ⟨fun hy => hy.2,
            fun hy => ⟨hB, hy⟩⟩)).trans (h a ha hB)

section Charged

variable {ι σ α τ : Type} {spec : OracleSpec ι}

/-- A handler `so` charges the bad predicate `P` to the potential `Φ` at the queries satisfying
`allowed`: no step there lowers `Φ`, and from a state where `P` fails a step there fires `P` with
probability at most a weight `w` that it adds to `Φ` on every possible outcome. -/
structure IsChargedStep (so : QueryImpl spec (StateT σ ProbComp)) (allowed : ι → Prop)
    (P : σ → Prop) (Φ : σ → ℝ≥0∞) : Prop where
  /-- No allowed step lowers the potential. -/
  mono : ∀ t, allowed t → ∀ s, ∀ z ∈ support ((so t).run s), Φ s ≤ Φ z.2
  /-- From a state where `P` fails, an allowed step fires `P` with probability at most a weight
  it adds to the potential. -/
  step : ∀ t, allowed t → ∀ s, ¬P s → ∃ w : ℝ≥0∞,
    Pr{let z ← (so t).run s}[P z.2] ≤ w ∧ ∀ z ∈ support ((so t).run s), w + Φ s ≤ Φ z.2

/-- **The charged first-fire bound with a terminal continuation.** The handler `so` charges `P` to
`Φ` at the allowed queries, and every query of `oa` is allowed. The run is followed by `g`, whose
result carries an event `Q` and a potential `Ψ` at least the `Φ` of the state `g` starts from;
from a final state where `P` fails, `g` fires `Q` with `Ψ ≤ K` with probability at most `K - Φ`.
Then from a state where `P` fails, the run followed by `g` fires `Q` with `Ψ ≤ K` with
probability at most `K - Φ s`. -/
theorem prEvent_bind_and_le_of_charged {so : QueryImpl spec (StateT σ ProbComp)}
    {allowed : ι → Prop} {P : σ → Prop} {Φ : σ → ℝ≥0∞} (h : IsChargedStep so allowed P Φ)
    (g : α × σ → ProbComp τ) (Q : τ → Prop) (Ψ : τ → ℝ≥0∞) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (hgmono : ∀ z, ∀ y ∈ support (g z), Φ z.2 ≤ Ψ y)
    (hg : ∀ z, ¬P z.2 → Pr{let y ← g z}[Q y ∧ Ψ y ≤ K] ≤ K - Φ z.2)
    {oa : OracleComp spec α} (hoa : AllQueriesSatisfy oa allowed) :
    ∀ s, ¬P s → Pr{let y ← (simulateQ so oa).run s >>= g}[Q y ∧ Ψ y ≤ K] ≤ K - Φ s := by
  -- Induct on `oa`: a step fires `P` with probability at most its weight `w`; from the other
  -- outcomes the rest is charged by induction against the potential raised by `w`.
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro s hs
    rw [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hg (x, s) hs
  | query_bind t k ih =>
    intro s hs
    rw [allQueriesSatisfy_query_bind_iff] at hoa
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    obtain ⟨w, hw, hΦ⟩ := h.step t hoa.1 s hs
    by_cases hK' : w + Φ s ≤ K
    · refine (prEvent_bind_le_add_of_not_bad _ _ (fun z => P z.2) _ (K - (w + Φ s))
        fun z hz hz' => ?_).trans ?_
      · exact (ih z.1 (hoa.2 z.1) z.2 hz').trans (tsub_le_tsub_left (hΦ z hz) K)
      · calc _ ≤ w + (K - (w + Φ s)) := by gcongr
          _ = K - Φ s := by
            rw [tsub_add_eq_tsub_tsub_swap, add_tsub_cancel_of_le (ENNReal.le_sub_of_add_le_right
              (ne_top_of_le_ne_top hK (le_add_self.trans hK')) hK')]
    · -- Every outcome has a potential above `K`.
      refine (le_of_le_of_eq (prEvent_mono_of_support _ _ (fun _ => False)
        fun y hy hQ => hK' ?_) (prEvent_false _)).trans zero_le
      obtain ⟨z, hz, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
      obtain ⟨z', hz', hy⟩ := (mem_support_bind_iff _ _ _).1 hy
      have hrun : w + Φ s ≤ Φ z'.2 :=
        (hoa.2 z.1).holds_of_mem_support_run_simulateQ (fun s' => w + Φ s ≤ Φ s')
          (fun t' ht' s' hs' z'' hz'' => hs'.trans (h.mono t' ht' s' z'' hz'')) (hΦ z hz) hz'
      exact (hrun.trans (hgmono z' y hy)).trans hQ.2

end Charged

end SLHDSA.Security
