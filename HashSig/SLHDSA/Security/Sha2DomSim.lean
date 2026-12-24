/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Dom

/-!
# The simulator's steps are dominated by the role world

The steps of the simulated world at the adversary's `outer` and `hmsg` strings: the simulator
answers from its memo, from `PRF_msg` when the string holds an inner HMAC digest it saw, from an
MGF1 block part and rest when the string is the block of a digest it gave, and otherwise from the
role oracle, and records its answer in the memo. Each step, read through `sha2View`, is dominated
by the role world's step (`Sha2StepDom`).

## Main statements

* `sha2StepDom_sim_outer`: the step at an `outer` string.
* `sha2StepDom_sim_hmsg`: the step at an `hmsg` string.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}

/-! ## The simulator's memo -/

/-- The simulator's state with an answer `v` recorded at the role string `j`. -/
@[expose] def sha2MemoUpd (st : Sha2SimState vp) (j : Sha2Role vp)
    (v : (sha2RoleSpec vp).Range j) : Sha2SimState vp :=
  { st with memo := st.memo.cacheQuery j v }

/-- **A new memo entry** adds exactly itself to the sources. -/
theorem sha2Src_memo_add {st st' : Sha2SimState vp} {E : (sha2ExtSpec vp).QueryCache}
    {j₀ : Sha2Role vp} (u : (sha2RoleSpec vp).Range j₀)
    (hmemo : st'.memo = st.memo.cacheQuery j₀ u) (h₀ : st.memo j₀ = none) (j : Sha2Role vp)
    (v : (sha2RoleSpec vp).Range j) :
    Sha2Src (st', E) j v ↔
      Sha2Src (st, E) j v ∨ (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨j₀, u⟩ := by
  simp only [sha2Src_iff, hmemo, cacheQuery_eq_some_iff_of_none h₀]
  tauto

/-- A simulator step that queries one oracle of the extended specification. -/
theorem sha2TImpl_run_role_of_query {j : Sha2Role vp} {t₀ : (sha2ExtSpec vp).Domain}
    {p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache}
    (G : (sha2ExtSpec vp).Range t₀ → (sha2RoleSpec vp).Range j)
    (st' : (sha2ExtSpec vp).Range t₀ → Sha2SimState vp)
    (h : (sha2SimRole vp j).run p.1 = (query (spec := unifSpec + sha2ExtSpec vp) (.inr t₀) :
      OracleComp _ _) >>= fun u => pure (G u, st' u)) :
    (sha2TImpl vp true (.inr (.inr j))).run p = (fun y => (G y.1, (st' y.1, y.2))) <$>
      ((sha2ExtSpec vp).randomOracle t₀).run p.2 := by
  rw [sha2TImpl_run]
  change _ <$> (simulateQ (sha2ExtSpec vp).romImpl ((sha2SimRole vp j).run p.1)).run p.2 = _
  rw [h, bind_pure_comp, simulateQ_map, StateT.run_map]
  erw [simulateQ_romImpl_roQuery]
  rw [Functor.map_map]
  rfl

/-- A simulator step that answers from the memo. -/
theorem sha2TImpl_run_role_of_pure {j : Sha2Role vp}
    {p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache} (v : (sha2RoleSpec vp).Range j)
    (h : (sha2SimRole vp j).run p.1 = pure (v, p.1)) :
    (sha2TImpl vp true (.inr (.inr j))).run p = pure (v, p) := by
  rw [sha2TImpl_run]
  change _ <$> (simulateQ (sha2ExtSpec vp).romImpl ((sha2SimRole vp j).run p.1)).run p.2 = _
  rw [h, simulateQ_pure, StateT.run_pure, map_pure]

/-- A step answered from the memo is dominated. -/
theorem sha2StepDom_sim_memo {j : Sha2Role vp} {p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache}
    (hb : ¬sha2Bad p) {v : (sha2RoleSpec vp).Range j} (hm : p.1.memo j = some v)
    (h : (sha2SimRole vp j).run p.1 = pure (v, p.1)) :
    Sha2StepDom ((sha2TImpl vp true (.inr (.inr j))).run p)
      ((sha2W1SubImpl vp (.inr (.inr j))).run (sha2View p)) := by
  have hv : sha2View p j = some v := sha2View_apply_of_src hb (Or.inr (Or.inl hm))
  rw [sha2TImpl_run_role_of_pure v h, sha2W1SubImpl_run_role, randomOracle.run_eq, hv, map_pure]
  exact Sha2StepDom.of_same fun _ _ => Iff.rfl

/-- **A step that queries the role oracle at its string and records the answer** is
dominated. -/
theorem sha2StepDom_role_memo {j : Sha2Role vp}
    {p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache} (hinv : Sha2Inv p) (hb : ¬sha2Bad p)
    (hm : p.1.memo j = none) (st' : (sha2RoleSpec vp).Range j → Sha2SimState vp)
    (hst' : ∀ u, (st' u).memo = p.1.memo.cacheQuery j u)
    (h : (sha2SimRole vp j).run p.1 = extRole vp j >>= fun u => pure (u, st' u)) :
    Sha2StepDom ((sha2TImpl vp true (.inr (.inr j))).run p)
      ((sha2W1SubImpl vp (.inr (.inr j))).run (sha2View p)) := by
  obtain ⟨st, E⟩ := p
  rw [sha2TImpl_run_role_of_query (t₀ := .inl j) id st' h, sha2W1SubImpl_run_role]
  cases hE : E (.inl j) with
  | some v =>
      have hv : sha2View (st, E) j = some v := sha2View_apply_of_src hb (Or.inl hE)
      rw [randomOracle.run_eq, hE, randomOracle.run_eq, hv, map_pure, map_pure]
      exact Sha2StepDom.of_same fun j' w => by
        rw [sha2Src_memo_add v (hst' v) hm]
        exact ⟨fun h => h.elim id fun h => by cases h; exact Or.inl hE, Or.inl⟩
  | none =>
      rw [randomOracle.run_eq, hE]
      have h₁ := Sha2StepDom.of_draw hb (j₀ := j) id
        (fun u => (st' u, E.cacheQuery (.inl j) u)) fun u j' w => by
          rw [sha2Src_memo_add u (hst' u) hm, sha2Src_role_add u rfl hinv hE]
          tauto
      refine Sha2StepDom.congr ?_ EvalDistEq.rfl h₁
      rw [map_bind]
      simp only [map_eq_bind_pure_comp]
      exact EvalDistEq.rfl

/-! ## The step at an `outer` string -/

theorem sha2SimRole_outer_run_of_memo {k : Bytes vp.params.n} {e : Bytes (sha2Dl vp)}
    {st : Sha2SimState vp} {v : Bytes vp.params.n} (hm : st.memo (.outer k e) = some v) :
    (sha2SimRole vp (.outer k e)).run st = pure (v, st) := by
  simp [sha2SimRole, hm]
  rfl

theorem sha2SimRole_outer_run_of_revI {k : Bytes vp.params.n} {e : Bytes (sha2Dl vp)}
    {st : Sha2SimState vp} {o : Bytes vp.params.n} {msg : List Byte}
    (hm : st.memo (.outer k e) = none) (hr : st.revI (k, e) = some (o, msg)) :
    (sha2SimRole vp (.outer k e)).run st =
      (query (spec := unifSpec + sha2ExtSpec vp) (.inr (.inr (.inr (.inr ⟨k, o, msg⟩)))) :
        OracleComp _ _) >>= fun u => pure (u, sha2MemoUpd st (.outer k e) u) := by
  simp [sha2SimRole, sha2SimOuterFresh, hm, hr, sha2MemoUpd, extPr, liftM]
  rfl

theorem sha2SimRole_outer_run_of_none {k : Bytes vp.params.n} {e : Bytes (sha2Dl vp)}
    {st : Sha2SimState vp} (hm : st.memo (.outer k e) = none) (hr : st.revI (k, e) = none) :
    (sha2SimRole vp (.outer k e)).run st =
      extRole vp (.outer k e) >>= fun u => pure (u, sha2MemoUpd st (.outer k e) u) := by
  simp [sha2SimRole, sha2SimOuterFresh, hm, hr, sha2MemoUpd, extOuter, liftM]
  rfl

/-- **The simulator's step at an `outer` string** is dominated. -/
theorem sha2StepDom_sim_outer (k : Bytes vp.params.n) (e : Bytes (sha2Dl vp))
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) (hinv : Sha2Inv p) (hb : ¬sha2Bad p) :
    Sha2StepDom ((sha2TImpl vp true (.inr (.inr (.outer k e)))).run p)
      ((sha2W1SubImpl vp (.inr (.inr (.outer k e)))).run (sha2View p)) := by
  obtain ⟨st, E⟩ := p
  cases hm : st.memo (.outer k e) with
  | some v => exact sha2StepDom_sim_memo hb hm (sha2SimRole_outer_run_of_memo hm)
  | none =>
      cases hr : st.revI (k, e) with
      | none =>
          exact sha2StepDom_role_memo hinv hb hm (fun u => sha2MemoUpd st (.outer k e) u)
            (fun _ => rfl) (sha2SimRole_outer_run_of_none hm hr)
      | some om =>
          obtain ⟨o, msg⟩ := om
          have hE : E (.inl (.inner k o msg)) = some e := hinv.revI k e o msg hr
          rw [sha2TImpl_run_role_of_query (t₀ := .inr (.inr (.inr ⟨k, o, msg⟩))) id
            (fun u => sha2MemoUpd st (.outer k e) u) (sha2SimRole_outer_run_of_revI hm hr),
            sha2W1SubImpl_run_role]
          cases hP : E (.inr (.inr (.inr ⟨k, o, msg⟩))) with
          | some w =>
              have hsw : Sha2Src (st, E) (.outer k e) w := Or.inr (Or.inr (Or.inr ⟨o, msg, hE, hP⟩))
              have hv : sha2View (st, E) (.outer k e) = some w := sha2View_apply_of_src hb hsw
              rw [randomOracle.run_eq, hP, randomOracle.run_eq, hv, map_pure, map_pure]
              exact Sha2StepDom.of_same fun j w' => by
                rw [sha2Src_memo_add (j₀ := .outer k e) w rfl hm]
                exact ⟨fun h => h.elim id fun h => by cases h; exact hsw, Or.inl⟩
          | none =>
              rw [randomOracle.run_eq, hP]
              have h₁ := Sha2StepDom.of_draw hb (j₀ := .outer k e) id
                (fun u => (sha2MemoUpd st (.outer k e) u,
                  E.cacheQuery (.inr (.inr (.inr ⟨k, o, msg⟩))) u)) fun u j w => by
                  rw [sha2Src_memo_add u rfl hm, sha2Src_pr_add (y := ⟨k, o, msg⟩) u hP hE]
                  tauto
              refine Sha2StepDom.congr ?_ EvalDistEq.rfl h₁
              rw [map_bind]
              simp only [map_eq_bind_pure_comp]
              exact EvalDistEq.rfl

/-! ## The step at an `hmsg` string -/

/-- Two updates of a cache at different points commute. -/
theorem cacheQuery_comm {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} (c : spec.QueryCache)
    {t₁ t₂ : ι} (h : t₁ ≠ t₂) (u₁ : spec.Range t₁) (u₂ : spec.Range t₂) :
    (c.cacheQuery t₁ u₁).cacheQuery t₂ u₂ = (c.cacheQuery t₂ u₂).cacheQuery t₁ u₁ := by
  refine QueryCache.ext fun t => ?_
  by_cases h₁ : t = t₁
  · subst h₁
    rw [QueryCache.cacheQuery_of_ne _ _ h, QueryCache.cacheQuery_self,
      QueryCache.cacheQuery_self]
  · by_cases h₂ : t = t₂
    · subst h₂
      rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_of_ne _ _ h₁,
        QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ h₂, QueryCache.cacheQuery_of_ne _ _ h₁,
        QueryCache.cacheQuery_of_ne _ _ h₁, QueryCache.cacheQuery_of_ne _ _ h₂]

/-- A string the block parser reads as block `c` at the digest `d` is `d ‖ ctr_c`, with `c` one of
the blocks of `H_msg`. -/
theorem sha2BlockParse_eq_some {rest : List Byte} {d : Bytes (sha2Dl vp)} {c : ℕ}
    (h : sha2BlockParse vp rest = some (d, c)) :
    c < sha2MgfBlocks vp ∧ rest = d.toList ++ mgfCounter c := by
  unfold sha2BlockParse at h
  split_ifs at h with hl
  obtain ⟨c', hc', heq⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  refine ⟨List.mem_range.1 (List.mem_of_find?_eq_some hc'), ?_⟩
  have hp : decide (rest.drop (sha2Dl vp) = mgfCounter c') = true :=
    List.find?_some (p := fun c => decide (rest.drop (sha2Dl vp) = mgfCounter c)) hc'
  rw [toList_bytesOfList_of_le (by omega), ← of_decide_eq_true hp]
  exact (List.take_append_drop _ _).symm

/-- The simulator's state after a fresh digest `v` at `R ‖ PK.seed ‖ rest`, recorded as the digest
of the input whose digest string it is. -/
@[expose] def sha2RevHUpd (st : Sha2SimState vp) (r s : Bytes vp.params.n) (rest : List Byte)
    (v : Bytes (sha2Dl vp)) : Sha2SimState vp :=
  if vp.params.n ≤ rest.length ∧ st.revH (r, s, v) = none then
    { st with revH := Function.update st.revH (r, s, v) (some (sha2DigParse vp r s rest)) }
  else st

theorem sha2RevHUpd_memo (st : Sha2SimState vp) (r s : Bytes vp.params.n) (rest : List Byte)
    (v : Bytes (sha2Dl vp)) : (sha2RevHUpd st r s rest v).memo = st.memo := by
  unfold sha2RevHUpd
  split_ifs <;> rfl

theorem sha2SimRole_hmsg_run_of_memo {r s : Bytes vp.params.n} {rest : List Byte}
    {st : Sha2SimState vp} {v : Bytes (sha2Dl vp)} (hm : st.memo (.hmsg r s rest) = some v) :
    (sha2SimRole vp (.hmsg r s rest)).run st = pure (v, st) := by
  simp [sha2SimRole, hm]
  rfl

theorem sha2SimRole_hmsg_run_of_route {r s : Bytes vp.params.n} {rest : List Byte}
    {st : Sha2SimState vp} {i : Sha2BlkIdx vp} (hm : st.memo (.hmsg r s rest) = none)
    (hr : Sha2SimState.blockRoute vp st r s rest = some i) :
    (sha2SimRole vp (.hmsg r s rest)).run st =
      extBl vp i >>= fun a => extTl vp i >>= fun b =>
        pure (sha2BlkVal vp a b, sha2MemoUpd st (.hmsg r s rest) (sha2BlkVal vp a b)) := by
  simp [sha2SimRole, sha2SimHmsgFresh, hm, hr, sha2MemoUpd, liftM]
  rfl

theorem sha2SimRole_hmsg_run_of_none {r s : Bytes vp.params.n} {rest : List Byte}
    {st : Sha2SimState vp} (hm : st.memo (.hmsg r s rest) = none)
    (hr : Sha2SimState.blockRoute vp st r s rest = none) :
    (sha2SimRole vp (.hmsg r s rest)).run st =
      extHmsg vp r s rest >>= fun v =>
        pure (v, sha2MemoUpd (sha2RevHUpd st r s rest v) (.hmsg r s rest) v) := by
  simp only [sha2SimRole, sha2SimHmsgFresh, StateT.run_bind, StateT.run_get, pure_bind, hm, hr,
    liftM, bind_assoc, StateT.run_monadLift, monadLift_self]
  refine bind_congr fun v => ?_
  by_cases h : vp.params.n ≤ rest.length ∧ st.revH (r, s, v) = none <;>
    simp [h, sha2RevHUpd, sha2MemoUpd] <;> rfl

/-- The simulator's step at a block it routes: the part, then the rest. -/
theorem sha2TImpl_run_sim_block (x : Sha2HmsgIn vp) (c : ℕ) (d : Bytes (sha2Dl vp))
    (st : Sha2SimState vp) (E : (sha2ExtSpec vp).QueryCache)
    (h : (sha2SimRole vp (sha2BlkRole vp x d c)).run st =
      extBl vp (x, c) >>= fun a => extTl vp (x, c) >>= fun b =>
        pure (sha2BlkVal vp a b, sha2MemoUpd st (sha2BlkRole vp x d c) (sha2BlkVal vp a b))) :
    (sha2TImpl vp true (.inr (.inr (sha2BlkRole vp x d c)))).run (st, E) =
    ((sha2ExtSpec vp).randomOracle (.inr (.inl (x, c)))).run E >>= fun a =>
      ((sha2ExtSpec vp).randomOracle (.inr (.inr (.inl (x, c))))).run a.2 >>= fun b =>
        pure (sha2BlkVal vp a.1 b.1,
          (sha2MemoUpd st (sha2BlkRole vp x d c) (sha2BlkVal vp a.1 b.1), b.2)) := by
  rw [sha2TImpl_run]
  change _ <$> (simulateQ (sha2ExtSpec vp).romImpl
    ((sha2SimRole vp (sha2BlkRole vp x d c)).run st)).run E = _
  rw [h]
  erw [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_roQuery]
  refine (map_bind _ _ _).trans (bind_congr fun a => ?_)
  erw [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_roQuery]
  refine (map_bind _ _ _).trans (bind_congr fun b => ?_)
  erw [simulateQ_pure]
  rfl

/-- **The simulator's step at the MGF1 string of block `c` of a digest `d` it gave** is
dominated. -/
theorem sha2StepDom_sim_block (x : Sha2HmsgIn vp) {c : ℕ} (hc : c < sha2MgfBlocks vp)
    {d : Bytes (sha2Dl vp)} {st : Sha2SimState vp} {E : (sha2ExtSpec vp).QueryCache}
    (hb : ¬sha2Bad (st, E)) (hd : E (.inl (sha2DigRole vp x)) = some d)
    (hbt : (E (.inr (.inl (x, c)))).isSome = (E (.inr (.inr (.inl (x, c))))).isSome)
    (hm : st.memo (sha2BlkRole vp x d c) = none)
    (h : (sha2SimRole vp (sha2BlkRole vp x d c)).run st =
      extBl vp (x, c) >>= fun a => extTl vp (x, c) >>= fun b =>
        pure (sha2BlkVal vp a b, sha2MemoUpd st (sha2BlkRole vp x d c) (sha2BlkVal vp a b))) :
    Sha2StepDom ((sha2TImpl vp true (.inr (.inr (sha2BlkRole vp x d c)))).run (st, E))
      ((sha2W1SubImpl vp (.inr (.inr (sha2BlkRole vp x d c)))).run (sha2View (st, E))) := by
  have hT := sha2TImpl_run_sim_block x c d st E h
  rw [hT, sha2W1SubImpl_run_role]
  let e := sha2BlkEquiv (vp := vp) c
  cases hA : E (.inr (.inl (x, c))) with
  | some a =>
      obtain ⟨b, hB⟩ : ∃ b, E (.inr (.inr (.inl (x, c)))) = some b := by
        rw [hA] at hbt
        exact Option.isSome_iff_exists.1 hbt.symm
      have hsw : Sha2Src (st, E) (sha2BlkRole vp x d c) (sha2BlkVal vp a b) :=
        Or.inr (Or.inr (Or.inl ⟨x, c, d, a, b, rfl, rfl, hc, rfl, hd, hA, hB, rfl⟩))
      have hv := sha2View_apply_of_src hb hsw
      rw [randomOracle_run_bind_of_some hA, randomOracle_run_bind_of_some hB, randomOracle.run_eq,
        hv, map_pure]
      exact Sha2StepDom.of_same fun j w => by
        rw [sha2Src_memo_add (j₀ := sha2BlkRole vp x d c) _ rfl hm]
        exact ⟨fun h => h.elim id fun h => by cases h; exact hsw, Or.inl⟩
  | none =>
      have htl : E (.inr (.inr (.inl (x, c)))) = none := by
        rw [hA] at hbt
        simpa using hbt.symm
      have htl₁ : ∀ a : Bytes (sha2SliceLen vp c),
          (E.cacheQuery (.inr (.inl (x, c))) a) (.inr (.inr (.inl (x, c)))) = none := fun a => by
        rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
        exact htl
      let F : Bytes (sha2Dl vp) → Bytes (sha2Dl vp) ×
          (Sha2SimState vp × (sha2ExtSpec vp).QueryCache) := fun u =>
        (u, (sha2MemoUpd st (sha2BlkRole vp x d c) u,
          (E.cacheQuery (.inr (.inl (x, c))) (e u).1).cacheQuery (.inr (.inr (.inl (x, c))))
            (e u).2))
      have hT' : F <$> ($ᵗ (sha2RoleSpec vp).Range (sha2BlkRole vp x d c)) =ᵈ
          (((sha2ExtSpec vp).randomOracle (.inr (.inl (x, c)))).run E >>= fun a =>
            ((sha2ExtSpec vp).randomOracle (.inr (.inr (.inl (x, c))))).run a.2 >>= fun b =>
              pure (sha2BlkVal vp a.1 b.1,
                (sha2MemoUpd st (sha2BlkRole vp x d c) (sha2BlkVal vp a.1 b.1), b.2))) := by
        have hprog : (((sha2ExtSpec vp).randomOracle (.inr (.inl (x, c)))).run E >>= fun a =>
            ((sha2ExtSpec vp).randomOracle (.inr (.inr (.inl (x, c))))).run a.2 >>= fun b =>
              pure (sha2BlkVal vp a.1 b.1,
                (sha2MemoUpd st (sha2BlkRole vp x d c) (sha2BlkVal vp a.1 b.1), b.2))) =
            F <$> (do
              let a ← $ᵗ Bytes (sha2SliceLen vp c)
              let b ← $ᵗ Bytes (sha2Dl vp - sha2SliceLen vp c)
              pure (e.symm (a, b))) := by
          rw [randomOracle_run_bind_of_none hA, map_bind]
          refine bind_congr fun a => ?_
          rw [randomOracle_run_bind_of_none (htl₁ a), map_bind]
          refine bind_congr fun b => ?_
          simp only [map_pure, F, Equiv.apply_symm_apply]
          rfl
        rw [hprog]
        exact (EvalDistEq.map (SampleableType.evalDistEq_uniformSample_pair_of_bijective
          (f := fun a b => e.symm (a, b)) e.symm.bijective) F).symm
      refine Sha2StepDom.congr hT' EvalDistEq.rfl (Sha2StepDom.of_draw hb
        (j₀ := sha2BlkRole vp x d c) id (fun u => (F u).2) fun u j w => ?_)
      rw [sha2Src_memo_add (j₀ := sha2BlkRole vp x d c) u rfl hm]
      have h₁ := sha2Src_blk_add (st := st) hc (e u).1 (e u).2 hA htl hd j w
      rw [show sha2BlkVal vp (e u).1 (e u).2 = u from e.symm_apply_apply u,
        cacheQuery_comm E (t₁ := (.inr (.inr (.inl (x, c))) : (sha2ExtSpec vp).Domain))
          (t₂ := .inr (.inl (x, c))) (by simp)] at h₁
      rw [h₁]
      tauto

/-- **The simulator's step at an `hmsg` string** is dominated. -/
theorem sha2StepDom_sim_hmsg (r s : Bytes vp.params.n) (rest : List Byte)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) (hinv : Sha2Inv p) (hb : ¬sha2Bad p) :
    Sha2StepDom ((sha2TImpl vp true (.inr (.inr (.hmsg r s rest)))).run p)
      ((sha2W1SubImpl vp (.inr (.inr (.hmsg r s rest)))).run (sha2View p)) := by
  obtain ⟨st, E⟩ := p
  cases hm : st.memo (.hmsg r s rest) with
  | some v => exact sha2StepDom_sim_memo hb hm (sha2SimRole_hmsg_run_of_memo hm)
  | none =>
      cases hr : Sha2SimState.blockRoute vp st r s rest with
      | none =>
          exact sha2StepDom_role_memo hinv hb hm
            (fun v => sha2MemoUpd (sha2RevHUpd st r s rest v) (.hmsg r s rest) v)
            (fun v => congrArg (·.cacheQuery (Sha2Role.hmsg r s rest) v)
              (sha2RevHUpd_memo st r s rest v))
            (sha2SimRole_hmsg_run_of_none hm hr)
      | some i =>
          obtain ⟨x, c⟩ := i
          have h := sha2SimRole_hmsg_run_of_route hm hr
          unfold Sha2SimState.blockRoute at hr
          obtain ⟨⟨d, c'⟩, hp, hx⟩ := Option.bind_eq_some_iff.1 hr
          obtain ⟨x', hx', heq⟩ := Option.map_eq_some_iff.1 hx
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          obtain ⟨hc, rfl⟩ := sha2BlockParse_eq_some hp
          obtain ⟨rfl, rfl, hd⟩ := hinv.revH r s d x' hx'
          exact sha2StepDom_sim_block x' hc hb hd (hinv.blTl (x', c')) hm h

end SLHDSA.Security
