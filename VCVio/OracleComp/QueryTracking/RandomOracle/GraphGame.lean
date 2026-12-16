/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Hall
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# The random-oracle graph game

A lazy random oracle `H : X → Y` whose answers can be fed back as queries through an injective
`embed : Y → X` (a hash whose outputs are hashed again, as in a hash tree) builds a graph: each
fresh query `x` with answer `y` adds the nodes `x`, `embed y` and the edge `x → embed y`. The
adversary wins when a fresh answer lands on a node already present, `embed y ∈ V ∪ {x}`: an
existing image (a collision) or a node with no edge into it yet (a late preimage). Recording the
order matters: an answer that is queried later is an ordinary chain, an answer that was a node
before is not, and a predicate on the final cache cannot tell them apart.

`graphGameImpl` is the lazy random oracle (`QueryImpl.withCachingAux`) with the nodes and a flag
in its auxiliary state; private `unifSpec` draws are forwarded. A fresh answer at a state with
`n` cached queries has at most `2n + 1` nodes to land on, so a run with at most `q` cached
queries sets the flag with probability at most `q² / |Y|` (`prEvent_graphGameImpl_fired_le`,
through the potential engine of `FreshAnswer` with potential `n² / |Y|`). This is Lemma 10.22 of
the FAEST version-3 specification.

Discarding the auxiliary state gives the plain lazy random oracle
(`graphGameImpl_run_proj_eq`), so bounds proved with the flag transfer to runs of
`unifFwdImpl spec + spec.randomOracle`.
-/

public section

open OracleSpec MeasureTheory
open scoped ENNReal

namespace OracleComp

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-- The graph game's bookkeeping after a fresh answer `y` at `x`: the nodes gain `x` and
`embed y`, and the flag is set when `embed y` was already a node or is `x`. -/
@[expose] def graphGameStep (embed : Y → X) (x : X) (y : Y) (s : Finset X × Bool) :
    Finset X × Bool :=
  (insert (embed y) (insert x s.1), s.2 || decide (embed y ∈ insert x s.1))

/-- The lazy random oracle `X → Y` with the graph game's nodes and flag, private `unifSpec`
draws forwarded. -/
@[expose] noncomputable def graphGameImpl (embed : Y → X) :
    QueryImpl (unifSpec + (X →ₒ Y))
      (StateT ((X →ₒ Y).QueryCache × (Finset X × Bool)) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT ((X →ₒ Y).QueryCache × (Finset X × Bool)) ProbComp) +
    QueryImpl.withCachingAux (spec := X →ₒ Y) (m' := ProbComp) (fun _ _ _ s => s)
      (fun x _ s => (fun y : Y => (y, graphGameStep embed x y s)) <$> ($ᵗ Y : ProbComp Y))

variable (embed : Y → X)

/-- A private draw of the graph game leaves its state alone. -/
theorem graphGameImpl_run_inl (i : unifSpec.Domain)
    (s : (X →ₒ Y).QueryCache × (Finset X × Bool)) :
    (graphGameImpl embed (Sum.inl i)).run s =
      (fun u => (u, s)) <$> (liftM (OracleSpec.query i) : ProbComp (unifSpec.Range i)) := by
  simp [graphGameImpl]

/-- A query of the graph game: the cached answer, or a fresh uniform answer with the cache and
the bookkeeping updated. -/
theorem graphGameImpl_run_inr (x : X) (s : (X →ₒ Y).QueryCache × (Finset X × Bool)) :
    (graphGameImpl embed (Sum.inr x)).run s =
      match s.1 x with
      | some y => pure (y, s)
      | none => (fun y : Y => (y, (s.1.cacheQuery x y, graphGameStep embed x y s.2))) <$>
          ($ᵗ Y : ProbComp Y) := by
  rcases h : s.1 x with _ | y <;> simp [graphGameImpl, QueryImpl.withCachingAux_apply, h]

/-- The predicate the potential engine charges: the flag, or more than `2n` nodes for `n`
cached queries. The second never holds along a run from the empty state; carrying it makes
`|V| ≤ 2n` available at every step. -/
@[expose] def GraphGameBad (s : (X →ₒ Y).QueryCache × (Finset X × Bool)) : Prop :=
  s.2.2 = true ∨ 2 * s.1.enncard < (s.2.1.card : ℝ≥0∞)

/-- **The random-oracle graph game** (FAEST v3, Lemma 10.22): a run with at most `q` cached
queries lands a fresh answer on an existing node with probability at most `q² / |Y|`. -/
theorem prEvent_graphGameImpl_fired_le [Fintype Y] (hembed : Function.Injective embed) {α : Type}
    (oa : OracleComp (unifSpec + (X →ₒ Y)) α) (q : ℕ) :
    Pr{let z ← (simulateQ (graphGameImpl embed) oa).run (∅, ∅, false)}[
      z.2.2.2 = true ∧ z.2.1.enncard ≤ (q : ℝ≥0∞)] ≤ (q : ℝ≥0∞) ^ 2 / Fintype.card Y := by
  classical
  -- The potential `n² / |Y|`: a fresh answer at `n` cached queries fires with probability at
  -- most `(2n + 1) / |Y|`, which is the potential's increment.
  set ε : ℝ≥0∞ := (Fintype.card Y : ℝ≥0∞)⁻¹ with hε
  have hmono : ∀ (t : (unifSpec + (X →ₒ Y)).Domain) (s : (X →ₒ Y).QueryCache × (Finset X × Bool)),
      ∀ z ∈ support ((graphGameImpl embed t).run s),
        s.1.enncard ^ 2 * ε ≤ z.2.1.enncard ^ 2 * ε := by
    rintro (i | x) s z hz
    · rw [graphGameImpl_run_inl, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact le_rfl
    · rw [graphGameImpl_run_inr] at hz
      rcases h : s.1 x with _ | y <;> simp only [h] at hz
      · rw [support_map] at hz
        obtain ⟨u, -, rfl⟩ := hz
        gcongr
        exact QueryCache.enncard_mono (QueryCache.le_cacheQuery s.1 h)
      · rw [mem_support_pure_iff] at hz
        rw [hz]
  have hstep : ∀ (t : (unifSpec + (X →ₒ Y)).Domain)
      (s : (X →ₒ Y).QueryCache × (Finset X × Bool)), ¬ GraphGameBad s →
      (∃ a s', (graphGameImpl embed t).run s = pure (a, s') ∧ ¬ GraphGameBad s') ∨
      (∃ (samp : ProbComp ((unifSpec + (X →ₒ Y)).Range t))
        (upd : (unifSpec + (X →ₒ Y)).Range t → (X →ₒ Y).QueryCache × (Finset X × Bool))
        (w : ℝ≥0∞),
        (graphGameImpl embed t).run s = (fun u => (u, upd u)) <$> samp ∧
        Pr{let u ← samp}[GraphGameBad (upd u)] ≤ w ∧
        ∀ u, w + s.1.enncard ^ 2 * ε ≤ (upd u).1.enncard ^ 2 * ε) := by
    rintro (i | x) s hs
    · exact Or.inr ⟨_, fun _ => s, 0, graphGameImpl_run_inl embed i s, by simp [hs],
        fun _ => by simp⟩
    · rcases h : s.1 x with _ | y
      · refine Or.inr ⟨($ᵗ Y : ProbComp Y), fun y => (s.1.cacheQuery x y,
          graphGameStep embed x y s.2), (2 * s.1.enncard + 1) * ε, by
            rw [graphGameImpl_run_inr]; simp only [h]; rfl, ?_, fun y => ?_⟩
        · -- Firing means `embed y ∈ insert x V`, a set of at most `2n + 1` nodes.
          simp only [GraphGameBad, not_or, Bool.not_eq_true] at hs
          obtain ⟨hf, hV⟩ := hs
          have hfire : ∀ y, GraphGameBad (s.1.cacheQuery x y, graphGameStep embed x y s.2) →
              embed y ∈ insert x s.2.1 := by
            intro y hy
            simp only [GraphGameBad, graphGameStep, hf, Bool.false_or, decide_eq_true_eq,
              QueryCache.enncard_cacheQuery _ _ _ h] at hy
            rcases hy with hy | hy
            · exact hy
            · exfalso
              refine absurd hy (not_lt.2 ?_)
              calc ((insert (embed y) (insert x s.2.1)).card : ℝ≥0∞)
                  ≤ s.2.1.card + 2 := by
                    have := Finset.card_insert_le (embed y) (insert x s.2.1)
                    have := Finset.card_insert_le x s.2.1
                    exact_mod_cast (by omega)
                _ ≤ 2 * s.1.enncard + 2 := by gcongr; exact not_lt.1 hV
                _ = 2 * (s.1.enncard + 1) := by ring
          calc Pr{let y ← ($ᵗ Y : ProbComp Y)}[GraphGameBad (s.1.cacheQuery x y,
                graphGameStep embed x y s.2)]
              ≤ Pr{let y ← ($ᵗ Y : ProbComp Y)}[embed y ∈ insert x s.2.1] :=
                prEvent_mono _ _ _ fun y => hfire y
            _ = (Finset.univ.filter fun y => embed y ∈ insert x s.2.1).card /
                (Fintype.card Y : ℝ≥0∞) := SampleableType.prEvent_uniformSample _
            _ ≤ ((insert x s.2.1).card : ℝ≥0∞) / Fintype.card Y := by
                gcongr
                exact Finset.card_le_card_of_injOn embed (fun y hy => by simpa using hy)
                  hembed.injOn
            _ ≤ (2 * s.1.enncard + 1) * ε := by
                rw [div_eq_mul_inv]
                gcongr
                calc ((insert x s.2.1).card : ℝ≥0∞) ≤ s.2.1.card + 1 := by
                      exact_mod_cast Finset.card_insert_le x s.2.1
                  _ ≤ 2 * s.1.enncard + 1 := by gcongr; exact not_lt.1 hV
        · -- The potential grows from `n²` to `(n + 1)²`.
          simp only [QueryCache.enncard_cacheQuery _ _ _ h]
          rw [← add_mul]
          gcongr
          exact le_of_eq (by ring)
      · exact Or.inl ⟨y, s, by rw [graphGameImpl_run_inr]; simp only [h], hs⟩
  have key := prEvent_and_le_of_potential (graphGameImpl embed) GraphGameBad
    (fun s => s.1.enncard ^ 2 * ε) hmono hstep oa ((q : ℝ≥0∞) ^ 2 * ε)
    (ENNReal.mul_ne_top (by simp) (by simp [hε])) (∅, ∅, false)
    (by simp [GraphGameBad, QueryCache.enncard_empty])
  simp only [QueryCache.enncard_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, tsub_zero] at key
  rw [div_eq_mul_inv]
  refine le_trans (prEvent_mono _ _ _ fun z hz => ⟨Or.inl hz.1, ?_⟩) key
  exact mul_le_mul_left (pow_le_pow_left₀ zero_le hz.2 2) _

/-- **Discarding the bookkeeping gives the lazy random oracle**: the output and the cache of a
run of the graph game are those of a run of `unifFwdImpl (X →ₒ Y) + (X →ₒ Y).randomOracle`. -/
theorem graphGameImpl_run_proj_eq {α : Type} (oa : OracleComp (unifSpec + (X →ₒ Y)) α)
    (cache : (X →ₒ Y).QueryCache) (aux : Finset X × Bool) :
    Prod.map id Prod.fst <$> (simulateQ (graphGameImpl embed) oa).run (cache, aux) =
      (simulateQ (unifFwdImpl (X →ₒ Y) + (X →ₒ Y).randomOracle) oa).run cache := by
  -- Query by query.
  refine map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst ?_ oa (cache, aux)
  rintro (i | x) ⟨c, a⟩
  · rw [graphGameImpl_run_inl]
    simp [unifFwdImpl, Functor.map_map]
  · rw [graphGameImpl_run_inr, QueryImpl.add_apply_inr, randomOracle.run_eq]
    rcases h : c x with _ | y
    · simp [map_eq_bind_pure_comp]
    · simp

end OracleComp
