/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Hall
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.GraphGame

/-!
# The random-oracle graph game on a family of oracles, with a trace

`GraphGame.lean` plays the graph game on one oracle whose answers are fed back as queries. This
file plays it on any family `spec` of lazily sampled oracles, of which only the graph queries
(`graph t`) take part. The handler `tracedOracleImpl` records every fresh query with its answer
as a trace, newest first, and the game is read off the trace instead of a set of nodes and a
flag: each graph query `t` with answer `y` adds its query's nodes `nodeIn t` (a finite set, such
as the input and its blocks) and its answer's node `nodeOut t y`, and the game is won
(`GraphFlag`) when some graph answer's node was already a node when it was drawn, or is one of
its own query's nodes.

The trace keeps the order of the queries, so a statement can name the moment a value was
committed to: splitting the trace as `l₂ ++ l₁`, `l₁` is what was queried by then. Without a
win, no answer drawn later lands on a node of `l₁` (`nodeOut_not_mem_of_not_graphFlag`), so a
value that was a node then gets no new preimage. A straight-line extractor that looks up
preimages at commitment time relies on that (FAEST version 3, Lemma 10.19).

## Main results

* `prEvent_graphFlag_le` — with at most `k ≥ 1` nodes per query, if a fresh answer lands in a
  set `W` of nodes with probability at most `|W| · ε`, a run with at most `q` traced graph
  queries wins with probability at most `k q² ε` (Lemma 10.22 of the FAEST version-3
  specification, on a family of oracles).
* `nodeOut_not_mem_of_not_graphFlag` — without a win, later answers miss earlier nodes.
* `pairwise_nodeOut_ne_of_not_graphFlag` — without a win, the answers' nodes are distinct.
* `mem_trace_iff_of_mem_support_tracedOracleImpl` — the trace holds exactly the cached queries.
* `extends_of_mem_support_tracedOracleImpl`,
  `exists_of_mem_support_tracedOracleImpl_query_bind` — a run extends the trace and the cache,
  and a query's answer stays cached.
* `graphCount_le_of_mem_support_tracedOracleImpl` — the trace has at most as many graph queries
  as the run makes.
* `tracedOracleImpl_run_proj_eq` — dropping the trace gives `unifFwdImpl spec + spec.randomOracle`.
-/

public section

open OracleSpec MeasureTheory
open scoped ENNReal

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {N : Type} [DecidableEq N]

section Trace

variable (graph : ι → Bool) (nodeIn : ι → Finset N) (nodeOut : (t : ι) → spec.Range t → N)

/-- The number of graph queries (`graph t`) in a trace. -/
@[expose] def graphCount : List ((t : ι) × spec.Range t) → ℕ
  | [] => 0
  | e :: l => if graph e.1 then graphCount l + 1 else graphCount l

/-- The nodes of a trace of queries and answers, newest first: each graph query `⟨t, y⟩`
contributes the nodes `nodeIn t` of its query and the node `nodeOut t y` of its answer; other
queries contribute nothing. -/
@[expose] def graphNodes : List ((t : ι) × spec.Range t) → Finset N
  | [] => ∅
  | e :: l => if graph e.1 then insert (nodeOut e.1 e.2) (nodeIn e.1 ∪ graphNodes l)
      else graphNodes l

/-- The graph game's win on a trace, newest first: some graph query's answer node was already a
node when it was drawn, or is one of its own query's nodes. -/
@[expose] def GraphFlag : List ((t : ι) × spec.Range t) → Prop
  | [] => False
  | e :: l => GraphFlag l ∨ (graph e.1 = true ∧
      nodeOut e.1 e.2 ∈ nodeIn e.1 ∪ graphNodes graph nodeIn nodeOut l)

/-- A trace with `n` graph queries, each with at most `k` query nodes, has at most
`(k + 1) n` nodes. -/
theorem card_graphNodes_le {k : ℕ} (hk : ∀ t, graph t = true → (nodeIn t).card ≤ k) :
    ∀ l : List ((t : ι) × spec.Range t),
      (graphNodes graph nodeIn nodeOut l).card ≤ (k + 1) * graphCount graph l
  | [] => by simp [graphNodes]
  | e :: l => by
    have := card_graphNodes_le hk l
    by_cases hg : graph e.1 = true
    · have h1 := Finset.card_insert_le (nodeOut e.1 e.2)
        (nodeIn e.1 ∪ graphNodes graph nodeIn nodeOut l)
      have h2 := Finset.card_union_le (nodeIn e.1) (graphNodes graph nodeIn nodeOut l)
      have h3 := hk e.1 hg
      simp only [graphNodes, graphCount, hg, ↓reduceIte]
      rw [Nat.mul_succ]
      omega
    · simp only [graphNodes, graphCount, hg, Bool.false_eq_true, ↓reduceIte]
      exact this

/-- An older part of a trace has fewer nodes. -/
theorem graphNodes_subset_append : ∀ l₂ l₁ : List ((t : ι) × spec.Range t),
    graphNodes graph nodeIn nodeOut l₁ ⊆ graphNodes graph nodeIn nodeOut (l₂ ++ l₁)
  | [], _ => subset_rfl
  | e :: l₂, l₁ => by
    have := graphNodes_subset_append l₂ l₁
    simp only [List.cons_append, graphNodes]
    split_ifs
    · exact this.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
    · exact this

/-- **Without the win, old nodes get no new preimage**: if the trace `l₂ ++ l₁` (newest first)
has no win, no graph answer drawn after `l₁` lands on a node of `l₁`. -/
theorem nodeOut_not_mem_of_not_graphFlag : ∀ (l₂ l₁ : List ((t : ι) × spec.Range t)),
    ¬ GraphFlag graph nodeIn nodeOut (l₂ ++ l₁) → ∀ e ∈ l₂, graph e.1 = true →
      nodeOut e.1 e.2 ∉ graphNodes graph nodeIn nodeOut l₁
  | [], _, _, _, he, _ => absurd he (by simp)
  | e' :: l₂, l₁, hf, e, he, hg => by
    simp only [List.cons_append, GraphFlag, not_or, not_and] at hf
    rcases List.mem_cons.1 he with rfl | he
    · exact fun h => hf.2 hg
        (Finset.mem_union_right _ (graphNodes_subset_append graph nodeIn nodeOut l₂ l₁ h))
    · exact nodeOut_not_mem_of_not_graphFlag l₂ l₁ hf.1 e he hg

/-- A graph query of a trace contributes its query's nodes. -/
theorem nodeIn_subset_graphNodes : ∀ {l : List ((t : ι) × spec.Range t)} {e}, e ∈ l →
    graph e.1 = true → nodeIn e.1 ⊆ graphNodes graph nodeIn nodeOut l
  | e' :: l, e, he, hg => by
    simp only [graphNodes]
    rcases List.mem_cons.1 he with rfl | he
    · simp only [hg, ↓reduceIte]
      exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
    · have := nodeIn_subset_graphNodes he hg
      split_ifs
      · exact this.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
      · exact this

/-- A graph query of a trace contributes its answer's node. -/
theorem nodeOut_mem_graphNodes : ∀ {l : List ((t : ι) × spec.Range t)} {e}, e ∈ l →
    graph e.1 = true → nodeOut e.1 e.2 ∈ graphNodes graph nodeIn nodeOut l
  | e' :: l, e, he, hg => by
    simp only [graphNodes]
    rcases List.mem_cons.1 he with rfl | he
    · simp [hg]
    · have := nodeOut_mem_graphNodes he hg
      split_ifs <;> simp [this]

/-- A win in an older part of a trace is a win of the trace. -/
theorem graphFlag_append : ∀ (l₂ : List ((t : ι) × spec.Range t)) {l₁},
    GraphFlag graph nodeIn nodeOut l₁ → GraphFlag graph nodeIn nodeOut (l₂ ++ l₁)
  | [], _, h => h
  | _ :: l₂, _, h => Or.inl (graphFlag_append l₂ h)

/-- **Without the win, the answers' nodes are distinct**: two graph queries of a trace with no
win have different answer nodes (no collision). -/
theorem pairwise_nodeOut_ne_of_not_graphFlag : ∀ {l : List ((t : ι) × spec.Range t)},
    ¬ GraphFlag graph nodeIn nodeOut l →
      l.Pairwise fun e e' => graph e.1 = true → graph e'.1 = true →
        nodeOut e.1 e.2 ≠ nodeOut e'.1 e'.2
  | [], _ => List.Pairwise.nil
  | e :: l, hf => by
    simp only [GraphFlag, not_or, not_and] at hf
    refine List.Pairwise.cons (fun e' he' hg hg' heq => hf.2 hg ?_)
      (pairwise_nodeOut_ne_of_not_graphFlag hf.1)
    rw [heq]
    exact Finset.mem_union_right _ (nodeOut_mem_graphNodes graph nodeIn nodeOut he' hg')

end Trace

variable [DecidableEq ι] [∀ t, SampleableType (spec.Range t)]

variable (spec) in
/-- The lazy random oracle for `spec` with a trace of its fresh queries and answers, newest
first; private `unifSpec` draws forwarded. -/
@[expose] noncomputable def tracedOracleImpl :
    QueryImpl (unifSpec + spec)
      (StateT (spec.QueryCache × List ((t : ι) × spec.Range t)) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (spec.QueryCache × List ((t : ι) × spec.Range t)) ProbComp) +
    QueryImpl.withCachingAux (spec := spec) (m' := ProbComp) (fun _ _ _ s => s)
      (fun t _ (tr : List ((t : ι) × spec.Range t)) => (fun y : spec.Range t =>
        (y, (⟨t, y⟩ : (t : ι) × spec.Range t) :: tr)) <$>
        ($ᵗ spec.Range t : ProbComp (spec.Range t)))

/-- A private draw leaves the state alone. -/
theorem tracedOracleImpl_run_inl (i : unifSpec.Domain)
    (s : spec.QueryCache × List ((t : ι) × spec.Range t)) :
    (tracedOracleImpl spec (Sum.inl i)).run s =
      (fun u => (u, s)) <$> (liftM (OracleSpec.query i) : ProbComp (unifSpec.Range i)) := by
  simp [tracedOracleImpl]

/-- A query: the cached answer, or a fresh uniform answer, cached and traced. -/
theorem tracedOracleImpl_run_inr (t : ι) (s : spec.QueryCache × List ((t : ι) × spec.Range t)) :
    (tracedOracleImpl spec (Sum.inr t)).run s =
      match s.1 t with
      | some y => pure (y, s)
      | none => (fun y : spec.Range t => (y, (s.1.cacheQuery t y, ⟨t, y⟩ :: s.2))) <$>
          ($ᵗ spec.Range t : ProbComp (spec.Range t)) := by
  rcases h : s.1 t with _ | y <;> simp [tracedOracleImpl, QueryImpl.withCachingAux_apply, h]

variable (graph : ι → Bool) (nodeIn : ι → Finset N) (nodeOut : (t : ι) → spec.Range t → N)

/-- **The random-oracle graph game on a family of oracles**: if each graph query has at most
`k ≥ 1` query nodes and a fresh answer lands in a set `W` of nodes with probability at most
`|W| · ε`, a run whose trace has at most `q` graph queries wins with probability at most
`k q² ε`. -/
theorem prEvent_graphFlag_le {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∀ t, graph t = true → (nodeIn t).card ≤ k) (ε : ℝ≥0∞) (hε : ε ≠ ⊤)
    (hspread : ∀ t, graph t = true → ∀ W : Finset N,
      Pr{let y ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[nodeOut t y ∈ W] ≤ W.card * ε)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) (q : ℕ) :
    Pr{let z ← (simulateQ (tracedOracleImpl spec) oa).run (∅, [])}[
      GraphFlag graph nodeIn nodeOut z.2.2 ∧ graphCount graph z.2.2 ≤ q] ≤
        k * (q : ℝ≥0∞) ^ 2 * ε := by
  classical
  -- The potential `k n² ε` on the number `n` of graph queries traced: a fresh graph answer
  -- lands on one of at most `(k + 1) n + k ≤ k (2n + 1)` nodes, the potential's increment.
  let Φ : spec.QueryCache × List ((t : ι) × spec.Range t) → ℝ≥0∞ :=
    fun s => k * (graphCount graph s.2 : ℝ≥0∞) ^ 2 * ε
  have hmono : ∀ (t : (unifSpec + spec).Domain)
      (s : spec.QueryCache × List ((t : ι) × spec.Range t)),
      ∀ z ∈ support ((tracedOracleImpl spec t).run s), Φ s ≤ Φ z.2 := by
    rintro (i | t) s z hz
    · rw [tracedOracleImpl_run_inl, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact le_rfl
    · rw [tracedOracleImpl_run_inr] at hz
      rcases h : s.1 t with _ | y <;> simp only [h] at hz
      · rw [support_map] at hz
        obtain ⟨u, -, rfl⟩ := hz
        simp only [Φ, graphCount]
        gcongr
        split_ifs <;> simp
      · rw [mem_support_pure_iff] at hz
        rw [hz]
  have hstep : ∀ (t : (unifSpec + spec).Domain)
      (s : spec.QueryCache × List ((t : ι) × spec.Range t)),
      ¬ GraphFlag graph nodeIn nodeOut s.2 →
      (∃ a s', (tracedOracleImpl spec t).run s = pure (a, s') ∧
        ¬ GraphFlag graph nodeIn nodeOut s'.2) ∨
      (∃ (samp : ProbComp ((unifSpec + spec).Range t))
        (upd : (unifSpec + spec).Range t → spec.QueryCache × List ((t : ι) × spec.Range t))
        (w : ℝ≥0∞),
        (tracedOracleImpl spec t).run s = (fun u => (u, upd u)) <$> samp ∧
        Pr{let u ← samp}[GraphFlag graph nodeIn nodeOut (upd u).2] ≤ w ∧
        ∀ u, w + Φ s ≤ Φ (upd u)) := by
    rintro (i | t) s hs
    · exact Or.inr ⟨_, fun _ => s, 0, tracedOracleImpl_run_inl i s, by simp [hs],
        fun _ => by simp⟩
    · rcases h : s.1 t with _ | y
      · rcases hg : graph t with _ | _
        · -- Not a graph query: neither the win nor the count changes.
          refine Or.inr ⟨($ᵗ spec.Range t : ProbComp (spec.Range t)),
            fun y => (s.1.cacheQuery t y, ⟨t, y⟩ :: s.2), 0, by
              rw [tracedOracleImpl_run_inr]; simp only [h]; rfl, by simp [GraphFlag, hs, hg],
            fun y => by simp [Φ, graphCount, hg]⟩
        refine Or.inr ⟨($ᵗ spec.Range t : ProbComp (spec.Range t)),
          fun y => (s.1.cacheQuery t y, ⟨t, y⟩ :: s.2), k * (2 * graphCount graph s.2 + 1) * ε,
          by
            rw [tracedOracleImpl_run_inr]; simp only [h]; rfl, ?_, fun y => ?_⟩
        · -- Winning means landing in `nodeIn t ∪ V`, at most `k (2n + 1)` nodes.
          calc Pr{let y ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[
                GraphFlag graph nodeIn nodeOut ((⟨t, y⟩ : (t : ι) × spec.Range t) :: s.2)]
              ≤ Pr{let y ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[
                  nodeOut t y ∈ nodeIn t ∪ graphNodes graph nodeIn nodeOut s.2] :=
                prEvent_mono _ _ _ fun y hy => by
                  simp only [GraphFlag] at hy
                  exact (hy.resolve_left hs).2
            _ ≤ ((nodeIn t ∪ graphNodes graph nodeIn nodeOut s.2).card : ℝ≥0∞) * ε :=
                hspread t hg _
            _ ≤ k * (2 * graphCount graph s.2 + 1) * ε := by
                gcongr
                have := Finset.card_union_le (nodeIn t) (graphNodes graph nodeIn nodeOut s.2)
                have := card_graphNodes_le graph nodeIn nodeOut hk s.2
                have := hk t hg
                have : (k + 1) * graphCount graph s.2 ≤ k * (2 * graphCount graph s.2) := by
                  nlinarith
                exact_mod_cast (by rw [Nat.mul_succ]; omega)
        · -- The potential grows from `k n² ε` to `k (n + 1)² ε`.
          simp only [Φ, graphCount, hg, ↓reduceIte]
          rw [← add_mul, ← mul_add]
          gcongr
          push_cast
          exact le_of_eq (by ring)
      · exact Or.inl ⟨y, s, by rw [tracedOracleImpl_run_inr]; simp only [h], hs⟩
  have key := prEvent_and_le_of_potential (tracedOracleImpl spec)
    (fun s => GraphFlag graph nodeIn nodeOut s.2) Φ hmono hstep oa
    (k * (q : ℝ≥0∞) ^ 2 * ε) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) hε)
    (∅, []) (by simp [GraphFlag])
  simp only [Φ, graphCount, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_mul, tsub_zero] at key
  refine le_trans (prEvent_mono _ _ _ fun z hz => ⟨hz.1, ?_⟩) key
  gcongr
  exact_mod_cast hz.2

/-- **Discarding the trace gives the lazy random oracle**: the output and the cache of a run of
`tracedOracleImpl` are those of a run of `unifFwdImpl spec + spec.randomOracle`. -/
theorem tracedOracleImpl_run_proj_eq {α : Type} (oa : OracleComp (unifSpec + spec) α)
    (cache : spec.QueryCache) (tr : List ((t : ι) × spec.Range t)) :
    Prod.map id Prod.fst <$> (simulateQ (tracedOracleImpl spec) oa).run (cache, tr) =
      (simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run cache := by
  -- Query by query.
  refine map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst ?_ oa (cache, tr)
  rintro (i | t) ⟨c, a⟩
  · rw [tracedOracleImpl_run_inl]
    simp [unifFwdImpl, Functor.map_map]
  · rw [tracedOracleImpl_run_inr, QueryImpl.add_apply_inr, randomOracle.run_eq]
    rcases h : c t with _ | y
    · simp [map_eq_bind_pure_comp]
    · simp

/-- The trace gains at most as many graph queries as the run makes. -/
theorem graphCount_le_of_mem_support_tracedOracleImpl {α : Type}
    {oa : OracleComp (unifSpec + spec) α} {q : ℕ}
    (h : IsQueryBoundP oa (fun t => Sum.elim (fun _ => false) graph t = true) q)
    (s : spec.QueryCache × List ((t : ι) × spec.Range t))
    {z : α × (spec.QueryCache × List ((t : ι) × spec.Range t))}
    (hz : z ∈ support ((simulateQ (tracedOracleImpl spec) oa).run s)) :
    graphCount graph z.2.2 ≤ graphCount graph s.2 + q := by
  -- One step adds one graph entry exactly at a fresh graph query.
  refine h.cost_le_of_mem_support_run_simulateQ (fun s => graphCount graph s.2) ?_ ?_ s z hz
  · rintro (i | t) hp s w hw
    · simp at hp
    · rw [tracedOracleImpl_run_inr] at hw
      rcases hc : s.1 t with _ | y <;> simp only [hc] at hw
      · rw [support_map] at hw
        obtain ⟨u, -, rfl⟩ := hw
        simp only [graphCount]
        split_ifs <;> omega
      · rw [mem_support_pure_iff] at hw
        rw [hw]; exact Nat.le_succ _
  · rintro (i | t) hp s w hw
    · rw [tracedOracleImpl_run_inl, support_map] at hw
      obtain ⟨u, -, rfl⟩ := hw
      exact le_rfl
    · simp only [Sum.elim_inr, Bool.not_eq_true] at hp
      rw [tracedOracleImpl_run_inr] at hw
      rcases hc : s.1 t with _ | y <;> simp only [hc] at hw
      · rw [support_map] at hw
        obtain ⟨u, -, rfl⟩ := hw
        simp [graphCount, hp]
      · rw [mem_support_pure_iff] at hw
        rw [hw]

/-- If the trace holds exactly the cached queries with their answers, so does it after a
run. -/
theorem mem_trace_iff_of_mem_support_tracedOracleImpl_of {α : Type}
    (oa : OracleComp (unifSpec + spec) α) (s : spec.QueryCache × List ((t : ι) × spec.Range t))
    (hs : ∀ t (y : spec.Range t), (⟨t, y⟩ : (t : ι) × spec.Range t) ∈ s.2 ↔ s.1 t = some y)
    {z : α × (spec.QueryCache × List ((t : ι) × spec.Range t))}
    (hz : z ∈ support ((simulateQ (tracedOracleImpl spec) oa).run s))
    {t : ι} (y : spec.Range t) :
    (⟨t, y⟩ : (t : ι) × spec.Range t) ∈ z.2.2 ↔ z.2.1 t = some y := by
  -- The invariant: trace entries are cached with their answers, and every cached query is
  -- traced.
  let Inv : spec.QueryCache × List ((t : ι) × spec.Range t) → Prop := fun s =>
    (∀ e ∈ s.2, s.1 e.1 = some e.2) ∧
      ∀ t (y : spec.Range t), s.1 t = some y → (⟨t, y⟩ : (t : ι) × spec.Range t) ∈ s.2
  have hinv : QueryImpl.PreservesInv (tracedOracleImpl spec) Inv := by
    rintro (i | t) s hs w hw
    · rw [tracedOracleImpl_run_inl, support_map] at hw
      obtain ⟨u, -, rfl⟩ := hw
      exact hs
    · rw [tracedOracleImpl_run_inr] at hw
      rcases hc : s.1 t with _ | y <;> simp only [hc] at hw
      · rw [support_map] at hw
        obtain ⟨u, -, rfl⟩ := hw
        obtain ⟨h1, h2⟩ := hs
        have hne : ∀ e ∈ s.2, e.1 ≠ t := by
          rintro ⟨t', y'⟩ he het
          have := h1 _ he
          simp only at het this
          subst het
          rw [hc] at this
          exact absurd this (by simp)
        refine ⟨fun e he => ?_, fun t' y' hy' => ?_⟩
        · rcases List.mem_cons.1 he with rfl | he
          · simp
          · rw [QueryCache.cacheQuery_of_ne _ _ (hne e he)]
            exact h1 e he
        · by_cases ht : t' = t
          · subst ht
            simp only [QueryCache.cacheQuery_self, Option.some.injEq] at hy'
            subst hy'
            simp
          · rw [QueryCache.cacheQuery_of_ne _ _ ht] at hy'
            exact List.mem_cons_of_mem _ (h2 t' y' hy')
      · rw [mem_support_pure_iff] at hw
        rw [hw]
        exact hs
  obtain ⟨h1, h2⟩ := simulateQ_run_preservesInv _ Inv hinv oa s
    ⟨fun e he => (hs e.1 e.2).1 he, fun t y h => (hs t y).2 h⟩ z hz
  exact ⟨fun he => h1 _ he, h2 t y⟩

/-- From the empty state, the trace holds exactly the cached queries with their answers. -/
theorem mem_trace_iff_of_mem_support_tracedOracleImpl {α : Type}
    (oa : OracleComp (unifSpec + spec) α)
    {z : α × (spec.QueryCache × List ((t : ι) × spec.Range t))}
    (hz : z ∈ support ((simulateQ (tracedOracleImpl spec) oa).run (∅, [])))
    {t : ι} (y : spec.Range t) :
    (⟨t, y⟩ : (t : ι) × spec.Range t) ∈ z.2.2 ↔ z.2.1 t = some y :=
  mem_trace_iff_of_mem_support_tracedOracleImpl_of oa (∅, []) (by simp) hz y

/-- **A run only adds to the state**: the final trace extends the starting one by newer
entries, and the final cache extends the starting cache. -/
theorem extends_of_mem_support_tracedOracleImpl {α : Type} (oa : OracleComp (unifSpec + spec) α)
    (s : spec.QueryCache × List ((t : ι) × spec.Range t))
    {z : α × (spec.QueryCache × List ((t : ι) × spec.Range t))}
    (hz : z ∈ support ((simulateQ (tracedOracleImpl spec) oa).run s)) :
    (∃ l, z.2.2 = l ++ s.2) ∧ ∀ t (y : spec.Range t), s.1 t = some y → z.2.1 t = some y := by
  -- Both are preserved by every step: a fresh answer is cached at an uncached query.
  let Inv : spec.QueryCache × List ((t : ι) × spec.Range t) → Prop := fun s' =>
    (∃ l, s'.2 = l ++ s.2) ∧ ∀ t (y : spec.Range t), s.1 t = some y → s'.1 t = some y
  have hinv : QueryImpl.PreservesInv (tracedOracleImpl spec) Inv := by
    rintro (i | t) s' hs w hw
    · rw [tracedOracleImpl_run_inl, support_map] at hw
      obtain ⟨u, -, rfl⟩ := hw
      exact hs
    · rw [tracedOracleImpl_run_inr] at hw
      rcases hc : s'.1 t with _ | y <;> simp only [hc] at hw
      · rw [support_map] at hw
        obtain ⟨u, -, rfl⟩ := hw
        obtain ⟨⟨l, hl⟩, h2⟩ := hs
        refine ⟨⟨(⟨t, u⟩ : (t : ι) × spec.Range t) :: l, by simp [hl]⟩, fun t' y' hy' => ?_⟩
        have := h2 t' y' hy'
        by_cases ht : t' = t
        · subst ht
          rw [hc] at this
          exact absurd this (by simp)
        · rw [QueryCache.cacheQuery_of_ne _ _ ht]
          exact this
      · rw [mem_support_pure_iff] at hw
        rw [hw]
        exact hs
  exact simulateQ_run_preservesInv _ Inv hinv oa s ⟨⟨[], rfl⟩, fun _ _ h => h⟩ z hz

/-- **A query's answer is cached**: a run of a query followed by `f` continues from a state
that caches the query's answer `y` (the cached answer, if there was one) and extends the
starting state. -/
theorem exists_of_mem_support_tracedOracleImpl_query_bind {α : Type} (t : ι)
    (f : spec.Range t → OracleComp (unifSpec + spec) α)
    (s : spec.QueryCache × List ((t : ι) × spec.Range t))
    {z : α × (spec.QueryCache × List ((t : ι) × spec.Range t))}
    (hz : z ∈ support ((simulateQ (tracedOracleImpl spec)
      ((liftM ((unifSpec + spec).query (Sum.inr t)) : OracleComp (unifSpec + spec) _) >>=
        f)).run s)) :
    ∃ y s', s'.1 t = some y ∧ (∀ y', s.1 t = some y' → y' = y) ∧
      (∃ l, s'.2 = l ++ s.2) ∧ (∀ t' (y' : spec.Range t'), s.1 t' = some y' → s'.1 t' = some y') ∧
      z ∈ support ((simulateQ (tracedOracleImpl spec) (f y)).run s') := by
  rw [run_simulateQ_query_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨y, s'⟩, hy, hz⟩ := hz
  rw [tracedOracleImpl_run_inr] at hy
  rcases hc : s.1 t with _ | y0 <;> simp only [hc] at hy
  · rw [support_map] at hy
    obtain ⟨u, -, hu⟩ := hy
    simp only [Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    refine ⟨u, _, by simp, by simp, ⟨[_], rfl⟩, fun t' y' hy' => ?_, hz⟩
    by_cases ht : t' = t
    · subst ht
      rw [hc] at hy'
      exact absurd hy' (by simp)
    · rw [QueryCache.cacheQuery_of_ne _ _ ht]
      exact hy'
  · rw [mem_support_pure_iff, Prod.mk.injEq] at hy
    obtain ⟨h1, h2⟩ := hy
    subst h1 h2
    exact ⟨_, _, hc, fun y' h => (Option.some.inj h).symm, ⟨[], rfl⟩,
      fun _ _ h => h, hz⟩

end OracleComp
