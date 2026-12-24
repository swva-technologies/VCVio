/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2DomSim

/-!
# The role world is dominated by the simulated world until bad

Every step of the simulated world with `extra = true` keeps the invariant `Sha2Inv`, keeps a bad
state bad, and, read through `sha2View`, is dominated by the role world's step. So the role world
is dominated by the simulated world until bad (`sha2TImpl_dominatedUntilBad`).

## Main statements

* `sha2TImpl_preservesInv`, `sha2TImpl_preservesBadInv`: the invariant and bad states persist.
* `sha2TImpl_dominatedUntilBad`: the role world is dominated until bad.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}

/-! ## What a step may change -/

/-- **What a step of the simulated world may change**: it only adds oracle answers and memo
entries, records digests and inner digests that the role oracle holds, and adds block parts,
block rests and `PRF_msg` values only along with what the invariant asks of them. -/
structure Sha2StepPost (p p' : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) : Prop where
  le : p.2 ≤ p'.2
  memoLe : p.1.memo ≤ p'.1.memo
  memoInner : ∀ k o msg, p'.1.memo (.inner k o msg) = p.1.memo (.inner k o msg)
  revH : ∀ r s d x, p'.1.revH (r, s, d) = some x → p.1.revH (r, s, d) = some x ∨
    (x.1 = r ∧ x.2.1 = s ∧ p'.2 (.inl (sha2DigRole vp x)) = some d)
  revI : ∀ k e o msg, p'.1.revI (k, e) = some (o, msg) → p.1.revI (k, e) = some (o, msg) ∨
    p'.2 (.inl (.inner k o msg)) = some e
  blk : ∀ i, (p'.2 (.inr (.inl i)) ≠ p.2 (.inr (.inl i)) ∨
      p'.2 (.inr (.inr (.inl i))) ≠ p.2 (.inr (.inr (.inl i)))) →
    (p'.2 (.inr (.inl i))).isSome ∧ (p'.2 (.inr (.inr (.inl i)))).isSome ∧
      (p'.2 (.inl (sha2DigRole vp i.1))).isSome
  pr : ∀ y : Sha2PrfIn vp, p'.2 (.inr (.inr (.inr y))) ≠ p.2 (.inr (.inr (.inr y))) →
    (p'.2 (.inl (.inner y.skPrf y.optRand y.msg))).isSome

/-- More oracle answers and memo entries keep every source. -/
theorem sha2Src_mono_of_le {p p' : Sha2SimState vp × (sha2ExtSpec vp).QueryCache}
    (hE : p.2 ≤ p'.2) (hm : p.1.memo ≤ p'.1.memo) {j : Sha2Role vp}
    {v : (sha2RoleSpec vp).Range j} (hs : Sha2Src p j v) : Sha2Src p' j v := by
  obtain ⟨st, E⟩ := p
  obtain ⟨st', E'⟩ := p'
  have h₁ : Sha2Src (st, E') j v := sha2Src_mono (fun t v h => hE h) hs
  rcases h₁ with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (hm h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem Sha2StepPost.bad {p p' : Sha2SimState vp × (sha2ExtSpec vp).QueryCache}
    (h : Sha2StepPost p p') (hb : sha2Bad p) : sha2Bad p' := by
  obtain ⟨j, v, v', hv, hv', hne⟩ := hb
  exact ⟨j, v, v', sha2Src_mono_of_le h.le h.memoLe hv, sha2Src_mono_of_le h.le h.memoLe hv', hne⟩

theorem Sha2StepPost.inv {p p' : Sha2SimState vp × (sha2ExtSpec vp).QueryCache}
    (h : Sha2StepPost p p') (hinv : Sha2Inv p) : Sha2Inv p' where
  revH r s d x hx := by
    rcases h.revH r s d x hx with hx | hx
    · obtain ⟨h₁, h₂, h₃⟩ := hinv.revH r s d x hx
      exact ⟨h₁, h₂, h.le h₃⟩
    · exact hx
  revI k e o msg hx := by
    rcases h.revI k e o msg hx with hx | hx
    · exact h.le (hinv.revI k e o msg hx)
    · exact hx
  blTl i := by
    by_cases hc : p'.2 (.inr (.inl i)) ≠ p.2 (.inr (.inl i)) ∨
        p'.2 (.inr (.inr (.inl i))) ≠ p.2 (.inr (.inr (.inl i)))
    · obtain ⟨h₁, h₂, -⟩ := h.blk i hc
      rw [h₁, h₂]
    · push Not at hc
      rw [hc.1, hc.2]
      exact hinv.blTl i
  blDig i hi := by
    by_cases hc : p'.2 (.inr (.inl i)) ≠ p.2 (.inr (.inl i)) ∨
        p'.2 (.inr (.inr (.inl i))) ≠ p.2 (.inr (.inr (.inl i)))
    · exact (h.blk i hc).2.2
    · push Not at hc
      rw [hc.1] at hi
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hinv.blDig i hi)
      rw [h.le hd]
      rfl
  prInner y hy := by
    by_cases hc : p'.2 (.inr (.inr (.inr y))) ≠ p.2 (.inr (.inr (.inr y)))
    · exact h.pr y hc
    · push Not at hc
      rw [hc] at hy
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hinv.prInner y hy)
      rw [h.le hd]
      rfl
  memoInner k o msg := by rw [h.memoInner]; exact hinv.memoInner k o msg

/-! ## A query of a lazy random oracle -/

/-- After a query of a lazy random oracle, the cache holds the answer and is unchanged elsewhere. -/
theorem mem_support_randomOracle_run {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t, SampleableType (spec.Range t)] {t : ι} {c : spec.QueryCache}
    {z : spec.Range t × spec.QueryCache} (hz : z ∈ support ((spec.randomOracle t).run c)) :
    c ≤ z.2 ∧ z.2 t = some z.1 ∧ ∀ t', t' ≠ t → z.2 t' = c t' := by
  refine ⟨fun t' v h => cache_mono_of_mem_support_randomOracle_run hz h,
    cache_apply_of_mem_support_randomOracle_run hz, fun t' ht => ?_⟩
  rw [randomOracle.run_eq] at hz
  cases hct : c t with
  | some u =>
      rw [hct] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl
  | none =>
      rw [hct] at hz
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact QueryCache.cacheQuery_of_ne _ _ ht

/-- The outcomes of a step that queries one oracle of the extended specification. -/
theorem exists_of_mem_support_map_randomOracle_run {α : Type} {t₀ : (sha2ExtSpec vp).Domain}
    {E : (sha2ExtSpec vp).QueryCache} (G : (sha2ExtSpec vp).Range t₀ → α)
    (st' : (sha2ExtSpec vp).Range t₀ → Sha2SimState vp)
    {z : α × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)}
    (hz : z ∈ support ((fun y => (G y.1, (st' y.1, y.2))) <$>
      ((sha2ExtSpec vp).randomOracle t₀).run E)) :
    ∃ u E', z.2 = (st' u, E') ∧ E ≤ E' ∧ E' t₀ = some u ∧ ∀ t, t ≠ t₀ → E' t = E t := by
  rw [support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨h₁, h₂, h₃⟩ := mem_support_randomOracle_run hy
  exact ⟨y.1, y.2, rfl, h₁, h₂, h₃⟩

/-- A step that adds only role oracle answers, with the simulator's state changes allowed. -/
theorem Sha2StepPost.of_role {st st' : Sha2SimState vp} {E E' : (sha2ExtSpec vp).QueryCache}
    (hle : E ≤ E') (hframe : ∀ t, (∀ j, t ≠ .inl j) → E' t = E t)
    (hmemoLe : st.memo ≤ st'.memo)
    (hmemoInner : ∀ k o msg, st'.memo (.inner k o msg) = st.memo (.inner k o msg))
    (hrevH : ∀ r s d x, st'.revH (r, s, d) = some x → st.revH (r, s, d) = some x ∨
      (x.1 = r ∧ x.2.1 = s ∧ E' (.inl (sha2DigRole vp x)) = some d))
    (hrevI : ∀ k e o msg, st'.revI (k, e) = some (o, msg) → st.revI (k, e) = some (o, msg) ∨
      E' (.inl (.inner k o msg)) = some e) :
    Sha2StepPost (st, E) (st', E') where
  le := hle
  memoLe := hmemoLe
  memoInner := hmemoInner
  revH := hrevH
  revI := hrevI
  blk i hi := by
    rw [hframe _ (fun j => by simp), hframe (.inr (.inr (.inl i))) (fun j => by simp)] at hi
    simp at hi
  pr y hy := by
    rw [hframe _ (fun j => by simp)] at hy
    exact absurd rfl hy

/-- A step that adds one role oracle answer and keeps the simulator's state. -/
theorem Sha2StepPost.of_role_same {j₀ : Sha2Role vp} {st : Sha2SimState vp}
    {E E' : (sha2ExtSpec vp).QueryCache} (hle : E ≤ E')
    (hframe : ∀ t, t ≠ .inl j₀ → E' t = E t) : Sha2StepPost (st, E) (st, E') :=
  .of_role hle (fun t ht => hframe t (ht j₀)) le_rfl (fun _ _ _ => rfl)
    (fun _ _ _ _ h => Or.inl h) (fun _ _ _ _ h => Or.inl h)

/-! ## What each step changes -/

/-- A uniform draw of the simulated world leaves its state unchanged. -/
theorem sha2TImpl_unif_state {n : ℕ} {p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache}
    {z : Fin (n + 1) × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)}
    (hz : z ∈ support ((sha2TImpl vp true (.inl n)).run p)) : z.2 = p := by
  rw [sha2TImpl_run] at hz
  change z ∈ support (_ <$> (simulateQ (sha2ExtSpec vp).romImpl
    ((liftM (query (spec := unifSpec + sha2ExtSpec vp) (.inl n)) :
      StateT (Sha2SimState vp) (OracleComp (unifSpec + sha2ExtSpec vp)) _).run p.1)).run p.2) at hz
  simp only [liftM, StateT.run_monadLift, monadLift_self, support_map] at hz
  simp only [add_apply_inl, HasQuery.instOfMonadLift_query, bind_pure_comp, simulateQ_map,
    simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, QueryImpl.add_apply_inl,
    unifFwdImpl, QueryImpl.ofLift_eq_id', QueryImpl.liftTarget_apply, QueryImpl.id'_apply, id_map,
    StateT.run_map, StateT.run_monadLift, monadLift_self, Functor.map_map, MonadAttach.support_map,
    support_liftM, Set.range_id, Set.image_univ, Set.mem_image, Set.mem_range,
    exists_exists_eq_and, Prod.mk.eta] at hz
  obtain ⟨a, rfl⟩ := hz
  rfl

theorem Sha2StepPost.refl (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    Sha2StepPost p p where
  le := le_rfl
  memoLe := le_rfl
  memoInner _ _ _ := rfl
  revH _ _ _ _ h := Or.inl h
  revI _ _ _ _ h := Or.inl h
  blk _ h := by simp at h
  pr _ h := absurd rfl h

/-- The digest string of the input that the simulator parses off a string is that string. -/
theorem sha2DigRole_sha2DigParse {r s : Bytes vp.params.n} {rest : List Byte}
    (h : vp.params.n ≤ rest.length) :
    sha2DigRole vp (sha2DigParse vp r s rest) = .hmsg r s rest := by
  simp only [sha2DigRole, sha2DigParse, toList_bytesOfList_of_le h, List.take_append_drop]

/-- A step that adds one role oracle answer and records the answer in the memo. -/
theorem Sha2StepPost.of_role_memo {j₀ : Sha2Role vp} {st st' : Sha2SimState vp}
    {E E' : (sha2ExtSpec vp).QueryCache} (hle : E ≤ E')
    (hframe : ∀ t, t ≠ .inl j₀ → E' t = E t) (hj : ∀ k o msg, j₀ ≠ .inner k o msg)
    {u : (sha2RoleSpec vp).Range j₀} (hm : st.memo j₀ = none)
    (hst : st'.memo = st.memo.cacheQuery j₀ u)
    (hrevH : ∀ r s d x, st'.revH (r, s, d) = some x → st.revH (r, s, d) = some x ∨
      (x.1 = r ∧ x.2.1 = s ∧ E' (.inl (sha2DigRole vp x)) = some d))
    (hrevI : st'.revI = st.revI) : Sha2StepPost (st, E) (st', E') :=
  .of_role hle (fun t ht => hframe t (ht j₀)) (by rw [hst]; exact QueryCache.le_cacheQuery _ hm)
    (fun k o msg => by rw [hst, QueryCache.cacheQuery_of_ne _ _ (hj k o msg).symm]) hrevH
    (fun _ _ _ _ h => Or.inl (hrevI ▸ h))

/-- The digests the simulator records after a fresh digest. -/
theorem sha2RevHUpd_revH {st : Sha2SimState vp} {r s : Bytes vp.params.n} {rest : List Byte}
    {v : Bytes (sha2Dl vp)} {key : Bytes vp.params.n × Bytes vp.params.n × Bytes (sha2Dl vp)}
    {x : Sha2HmsgIn vp} (h : (sha2RevHUpd st r s rest v).revH key = some x) :
    st.revH key = some x ∨
      (key = (r, s, v) ∧ x = sha2DigParse vp r s rest ∧ vp.params.n ≤ rest.length) := by
  unfold sha2RevHUpd at h
  split_ifs at h with hc
  · by_cases hk : key = (r, s, v)
    · subst hk
      simp only [Function.update_self, Option.some.injEq] at h
      exact Or.inr ⟨rfl, h.symm, hc.1⟩
    · simp only [Function.update_of_ne hk] at h
      exact Or.inl h
  · exact Or.inl h

theorem sha2RevHUpd_revI (st : Sha2SimState vp) (r s : Bytes vp.params.n) (rest : List Byte)
    (v : Bytes (sha2Dl vp)) : (sha2RevHUpd st r s rest v).revI = st.revI := by
  unfold sha2RevHUpd
  split_ifs <;> rfl

/-- The inner digests the simulator records after an inner HMAC answer. -/
theorem sha2RevIUpd_revI {st : Sha2SimState vp} {k o : Bytes vp.params.n} {msg : List Byte}
    {e : Bytes (sha2Dl vp)} {k' : Bytes vp.params.n} {e' : Bytes (sha2Dl vp)}
    {om : Bytes vp.params.n × List Byte} (h : (sha2RevIUpd st k o msg e).revI (k', e') = some om) :
    st.revI (k', e') = some om ∨ ((k', e') = (k, e) ∧ om = (o, msg)) := by
  unfold sha2RevIUpd at h
  split_ifs at h with hc
  · by_cases hk : (k', e') = (k, e)
    · rw [hk] at h ⊢
      simp only [Function.update_self, Option.some.injEq] at h
      exact Or.inr ⟨rfl, h.symm⟩
    · simp only [Function.update_of_ne hk] at h
      exact Or.inl h
  · exact Or.inl h

/-- **Every step of the simulated world changes only what `Sha2StepPost` allows.** -/
theorem sha2TImpl_post (t : (sha2SubSpec vp).Domain)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) (hinv : Sha2Inv p)
    {z : (sha2SubSpec vp).Range t × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)}
    (hz : z ∈ support ((sha2TImpl vp true t).run p)) : Sha2StepPost p z.2 := by
  obtain ⟨st, E⟩ := p
  rcases t with n | q | j
  · rw [sha2TImpl_unif_state hz]
    exact .refl _
  · cases q with
    | thash s k xs =>
        rw [sha2TImpl_run_sig_thash] at hz
        obtain ⟨u, E', hz2, hle, -, hfr⟩ := exists_of_mem_support_map_randomOracle_run
          (fun w => w) (fun _ => st) hz
        rw [hz2]
        exact .of_role_same hle hfr
    | dig x =>
        rw [sha2TImpl_run_sig_dig] at hz
        obtain ⟨u, E', hz2, hle, -, hfr⟩ := exists_of_mem_support_map_randomOracle_run
          (fun _ => ()) (fun _ => st) hz
        rw [hz2]
        exact .of_role_same hle hfr
    | inner y =>
        rw [sha2TImpl_run_sig_inner] at hz
        obtain ⟨u, E', hz2, hle, -, hfr⟩ := exists_of_mem_support_map_randomOracle_run
          (fun _ => ()) (fun _ => st) hz
        rw [hz2]
        exact .of_role_same hle hfr
    | outer y =>
        obtain ⟨k, o, msg⟩ := y
        erw [sha2TImpl_run_sig_outer] at hz
        obtain ⟨a, ha, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
        obtain ⟨u, E', hz2, hle', hu', hfr'⟩ := exists_of_mem_support_map_randomOracle_run
          (fun w => w) (fun _ => st) hz
        obtain ⟨hle, ha₁, hfr⟩ := mem_support_randomOracle_run ha
        rw [hz2]
        have hE : ∀ t, t ≠ .inl (.inner k o msg) → t ≠ .inr (.inr (.inr ⟨k, o, msg⟩)) →
            E' t = E t := fun t h₁ h₂ => (hfr' t h₂).trans (hfr t h₁)
        exact {
          le := hle.trans hle'
          memoLe := le_rfl
          memoInner := fun _ _ _ => rfl
          revH := fun _ _ _ _ h => Or.inl h
          revI := fun _ _ _ _ h => Or.inl h
          blk := fun i hi => by
            rw [hE (.inr (.inl i)) (by simp) (by simp),
              hE (.inr (.inr (.inl i))) (by simp) (by simp)] at hi
            simp at hi
          pr := fun y hy => by
            by_cases hyk : y = ⟨k, o, msg⟩
            · subst hyk
              change (E' (.inl (.inner k o msg))).isSome
              rw [hfr' _ (by simp), ha₁]
              rfl
            · exact absurd (hE _ (by simp) (by simpa using hyk)) hy }
    | blk x c hc =>
        rw [sha2TImpl_run_sig_blk] at hz
        obtain ⟨a, ha, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
        obtain ⟨b, hb, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
        obtain ⟨u, E', hz2, hle₃, hu₃, hfr₃⟩ := exists_of_mem_support_map_randomOracle_run
          (fun w => w) (fun _ => st) hz
        obtain ⟨hle₁, ha₁, hfr₁⟩ := mem_support_randomOracle_run ha
        obtain ⟨hle₂, hb₂, hfr₂⟩ := mem_support_randomOracle_run hb
        rw [hz2]
        have hE : ∀ t, t ≠ .inl (sha2DigRole vp x) → t ≠ .inr (.inr (.inl (x, c))) →
            t ≠ .inr (.inl (x, c)) → E' t = E t :=
          fun t h₁ h₂ h₃ => ((hfr₃ t h₃).trans (hfr₂ t h₂)).trans (hfr₁ t h₁)
        exact {
          le := (hle₁.trans hle₂).trans hle₃
          memoLe := le_rfl
          memoInner := fun _ _ _ => rfl
          revH := fun _ _ _ _ h => Or.inl h
          revI := fun _ _ _ _ h => Or.inl h
          blk := fun i hi => by
            by_cases hi' : i = (x, c)
            · subst hi'
              refine ⟨by rw [hu₃]; rfl, ?_, ?_⟩
              · rw [hfr₃ _ (by simp), hb₂]
                rfl
              · rw [hfr₃ _ (by simp), hfr₂ _ (by simp), ha₁]
                rfl
            · rw [hE (.inr (.inl i)) (by simp) (by simp) (by simpa using hi'),
                hE (.inr (.inr (.inl i))) (by simp) (by simpa using hi') (by simp)] at hi
              simp at hi
          pr := fun y hy => absurd (hE _ (by simp) (by simp) (by simp)) hy }
  · cases j with
    | thash s k xs =>
        rw [sha2TImpl_run_role_of_simRole id (fun _ => st) (by
          change (fun u => (u, st)) <$> extRole vp (.thash s k xs) = _
          rw [map_eq_bind_pure_comp]
          rfl)] at hz
        obtain ⟨u, E', hz2, hle, -, hfr⟩ := exists_of_mem_support_map_randomOracle_run
          (fun w => w) (fun _ => st) hz
        rw [hz2]
        exact .of_role_same hle hfr
    | other x =>
        rw [sha2TImpl_run_role_of_simRole id (fun _ => st) (by
          change (fun u => (u, st)) <$> extRole vp (.other x) = _
          rw [map_eq_bind_pure_comp]
          rfl)] at hz
        obtain ⟨u, E', hz2, hle, -, hfr⟩ := exists_of_mem_support_map_randomOracle_run
          (fun w => w) (fun _ => st) hz
        rw [hz2]
        exact .of_role_same hle hfr
    | inner k o msg =>
        rw [sha2TImpl_run_role_of_simRole id _ (sha2SimRole_inner_run k o msg st)] at hz
        obtain ⟨u, E', hz2, hle, hu, hfr⟩ := exists_of_mem_support_map_randomOracle_run
          (t₀ := .inl (.inner k o msg)) (fun w => w) (fun u => sha2RevIUpd st k o msg u) hz
        rw [hz2]
        refine .of_role hle (fun t ht => hfr t (ht _)) ?_ ?_ ?_ ?_
        · unfold sha2RevIUpd
          split_ifs <;> exact le_rfl
        · intro _ _ _
          unfold sha2RevIUpd
          split_ifs <;> rfl
        · intro r s d x h
          unfold sha2RevIUpd at h
          split_ifs at h <;> exact Or.inl h
        · intro k' e' o' msg' h
          rcases sha2RevIUpd_revI h with h | ⟨hk, ho⟩
          · exact Or.inl h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho
            exact Or.inr hu
    | outer k e =>
        cases hm : st.memo (.outer k e) with
        | some v =>
            rw [sha2TImpl_run_role_of_pure v (sha2SimRole_outer_run_of_memo hm)] at hz
            rw [(mem_support_pure_iff _ _).1 hz]
            exact .refl _
        | none =>
            cases hr : st.revI (k, e) with
            | none =>
                rw [sha2TImpl_run_role_of_query (t₀ := .inl (.outer k e)) id
                  (fun u => sha2MemoUpd st (.outer k e) u)
                  (by exact sha2SimRole_outer_run_of_none hm hr)] at hz
                obtain ⟨u, E', hz2, hle, -, hfr⟩ := exists_of_mem_support_map_randomOracle_run
                  (t₀ := .inl (.outer k e)) (fun w => w)
                  (fun u => sha2MemoUpd st (.outer k e) u) hz
                rw [hz2]
                exact .of_role_memo hle hfr (fun _ _ _ h => by cases h) hm rfl
                  (fun _ _ _ _ h => Or.inl h) rfl
            | some om =>
                obtain ⟨o, msg⟩ := om
                have hE : E (.inl (.inner k o msg)) = some e := hinv.revI k e o msg hr
                rw [sha2TImpl_run_role_of_query (t₀ := .inr (.inr (.inr ⟨k, o, msg⟩))) id
                  (fun u => sha2MemoUpd st (.outer k e) u)
                  (sha2SimRole_outer_run_of_revI hm hr)] at hz
                obtain ⟨u, E', hz2, hle, -, hfr⟩ := exists_of_mem_support_map_randomOracle_run
                  (t₀ := .inr (.inr (.inr ⟨k, o, msg⟩))) (fun w => w)
                  (fun u => sha2MemoUpd st (.outer k e) u) hz
                rw [hz2]
                exact {
                  le := hle
                  memoLe := QueryCache.le_cacheQuery _ hm
                  memoInner := fun k o msg => QueryCache.cacheQuery_of_ne _ _ (by simp)
                  revH := fun _ _ _ _ h => Or.inl h
                  revI := fun _ _ _ _ h => Or.inl h
                  blk := fun i hi => by
                    rw [hfr (.inr (.inl i)) (by simp), hfr (.inr (.inr (.inl i))) (by simp)] at hi
                    simp at hi
                  pr := fun y hy => by
                    by_cases hyk : y = ⟨k, o, msg⟩
                    · subst hyk
                      change (E' (.inl (.inner k o msg))).isSome
                      rw [hle hE]
                      rfl
                    · exact absurd (hfr _ (by simpa using hyk)) hy }
    | hmsg r s rest =>
        cases hm : st.memo (.hmsg r s rest) with
        | some v =>
            rw [sha2TImpl_run_role_of_pure v (sha2SimRole_hmsg_run_of_memo hm)] at hz
            rw [(mem_support_pure_iff _ _).1 hz]
            exact .refl _
        | none =>
            cases hr : Sha2SimState.blockRoute vp st r s rest with
            | none =>
                rw [sha2TImpl_run_role_of_query (t₀ := .inl (.hmsg r s rest)) id
                  (fun v => sha2MemoUpd (sha2RevHUpd st r s rest v) (.hmsg r s rest) v)
                  (by exact sha2SimRole_hmsg_run_of_none hm hr)] at hz
                obtain ⟨u, E', hz2, hle, hu, hfr⟩ := exists_of_mem_support_map_randomOracle_run
                  (t₀ := .inl (.hmsg r s rest)) (fun w => w)
                  (fun v => sha2MemoUpd (sha2RevHUpd st r s rest v) (.hmsg r s rest) v) hz
                rw [hz2]
                refine .of_role_memo hle hfr (fun _ _ _ h => by cases h) hm
                  (congrArg (·.cacheQuery (Sha2Role.hmsg r s rest) u)
                    (sha2RevHUpd_memo st r s rest u)) (fun r' s' d x h => ?_)
                  (sha2RevHUpd_revI st r s rest u)
                rcases sha2RevHUpd_revH h with h | ⟨hk, rfl, hn⟩
                · exact Or.inl h
                · obtain ⟨rfl, hsd⟩ := Prod.mk.inj hk
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsd
                  refine Or.inr ⟨rfl, rfl, ?_⟩
                  have hX : (bytesOfList vp.params.n rest).toList ++ rest.drop vp.params.n =
                      rest := by
                    rw [toList_bytesOfList_of_le hn, List.take_append_drop]
                  simp only [sha2DigRole, sha2DigParse]
                  rw [hX]
                  exact hu
            | some i =>
                obtain ⟨x, c⟩ := i
                have h := sha2SimRole_hmsg_run_of_route hm hr
                unfold Sha2SimState.blockRoute at hr
                obtain ⟨⟨d, c'⟩, hp, hx⟩ := Option.bind_eq_some_iff.1 hr
                obtain ⟨x', hx', heq⟩ := Option.map_eq_some_iff.1 hx
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                obtain ⟨hc, rfl⟩ := sha2BlockParse_eq_some hp
                obtain ⟨rfl, rfl, hd⟩ := hinv.revH r s d x' hx'
                erw [sha2TImpl_run_sim_block x' c' d st E h] at hz
                obtain ⟨a, ha, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
                obtain ⟨b, hb, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
                have hz' := (mem_support_pure_iff _ _).1 hz
                obtain ⟨hle₁, ha₁, hfr₁⟩ := mem_support_randomOracle_run ha
                obtain ⟨hle₂, hb₂, hfr₂⟩ := mem_support_randomOracle_run hb
                rw [hz']
                have hE : ∀ t, t ≠ .inr (.inl (x', c')) → t ≠ .inr (.inr (.inl (x', c'))) →
                    b.2 t = E t := fun t h₁ h₂ => (hfr₂ t h₂).trans (hfr₁ t h₁)
                exact {
                  le := hle₁.trans hle₂
                  memoLe := QueryCache.le_cacheQuery _ hm
                  memoInner := fun k o msg => QueryCache.cacheQuery_of_ne _ _
                    (by simp [sha2BlkRole])
                  revH := fun _ _ _ _ h => Or.inl h
                  revI := fun _ _ _ _ h => Or.inl h
                  blk := fun i hi => by
                    by_cases hi' : i = (x', c')
                    · subst hi'
                      refine ⟨?_, by rw [hb₂]; rfl, ?_⟩
                      · rw [hfr₂ _ (by simp), ha₁]
                        rfl
                      · rw [(hle₁.trans hle₂) hd]
                        rfl
                    · rw [hE (.inr (.inl i)) (by simpa using hi') (by simp),
                        hE (.inr (.inr (.inl i))) (by simp) (by simpa using hi')] at hi
                      simp at hi
                  pr := fun y hy => absurd (hE _ (by simp) (by simp)) hy }

/-! ## Domination -/

theorem sha2TImpl_run_unif (n : ℕ) (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp true (.inl n)).run p = (fun u => (u, p)) <$> ($[0..n] : ProbComp _) := by
  rw [sha2TImpl_run]
  change (_ <$> (simulateQ (sha2ExtSpec vp).romImpl
    ((liftM (query (spec := unifSpec + sha2ExtSpec vp) (.inl n)) :
      StateT (Sha2SimState vp) (OracleComp (unifSpec + sha2ExtSpec vp)) _).run p.1)).run p.2) = _
  simp [unifFwdImpl]
  rfl

theorem sha2W1SubImpl_run_unif (n : ℕ) (c : (sha2RoleSpec vp).QueryCache) :
    (sha2W1SubImpl vp (.inl n)).run c = (fun u => (u, c)) <$> ($[0..n] : ProbComp _) := by
  change (simulateQ (sha2RoleSpec vp).romImpl
    (query (spec := unifSpec + sha2RoleSpec vp) (.inl n) : OracleComp _ _)).run c = _
  simp [unifFwdImpl]
  rfl

/-- **Every step of the simulated world is dominated by the role world's step.** -/
theorem sha2TImpl_stepDom (t : (sha2SubSpec vp).Domain)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) (hinv : Sha2Inv p) (hb : ¬sha2Bad p) :
    Sha2StepDom ((sha2TImpl vp true t).run p) ((sha2W1SubImpl vp t).run (sha2View p)) := by
  rcases t with n | q | j
  · rw [sha2TImpl_run_unif, sha2W1SubImpl_run_unif]
    refine Sha2StepDom.of_map ⟨fun z => (z.1, sha2View z.2), ?_, fun _ _ _ => rfl⟩
    rw [Functor.map_map]
  · cases q with
    | thash s k xs => exact Sha2StepDom.of_map (sha2Step_sig_thash s k xs p hinv hb)
    | dig x => exact Sha2StepDom.of_map (sha2Step_sig_dig x p hinv hb)
    | inner y => exact Sha2StepDom.of_map (sha2Step_sig_inner y p hinv hb)
    | outer y => exact sha2StepDom_sig_outer y.skPrf y.optRand y.msg p hinv hb
    | blk x c hc => exact sha2StepDom_sig_blk x c hc p hinv hb
  · cases j with
    | thash s k xs => exact Sha2StepDom.of_map (sha2Step_sim_thash s k xs p hinv hb)
    | other x => exact Sha2StepDom.of_map (sha2Step_sim_other x p hinv hb)
    | inner k o msg => exact Sha2StepDom.of_map (sha2Step_sim_inner k o msg p hinv hb)
    | outer k e => exact sha2StepDom_sim_outer k e p hinv hb
    | hmsg r s rest => exact sha2StepDom_sim_hmsg r s rest p hinv hb

theorem sha2TImpl_preservesInv : QueryImpl.PreservesInv (sha2TImpl vp true) Sha2Inv :=
  fun t p hp _ hz => (sha2TImpl_post t p hp hz).inv hp

/-- Bad states of the invariant stay bad states of the invariant. -/
theorem sha2TImpl_preservesBadInv :
    QueryImpl.PreservesInv (sha2TImpl vp true) (fun p => sha2Bad p ∧ Sha2Inv p) :=
  fun t p hp _ hz => ⟨(sha2TImpl_post t p hp.2 hz).bad hp.1, (sha2TImpl_post t p hp.2 hz).inv hp.2⟩

/-- **The role world is dominated by the simulated world until a bad state of the invariant.** -/
theorem sha2TImpl_dominatedUntilBad :
    QueryImpl.DominatedUntilBad (sha2TImpl vp true) (sha2W1SubImpl vp) sha2View Sha2Inv
      (fun p => sha2Bad p ∧ Sha2Inv p) := fun t p hinv hb Q => by
  refine le_trans (prEvent_mono_of_support _ _ _ fun z hz h => ⟨h.1, fun hbz => h.2 ⟨hbz,
    (sha2TImpl_post t p hinv hz).inv hinv⟩⟩) (sha2TImpl_stepDom t p hinv (fun h => hb ⟨h, hinv⟩) Q)

/-! ## Runs from the empty state -/

/-- The empty state of the simulated world keeps the invariant. -/
theorem sha2Inv_init : Sha2Inv (Sha2SimState.init vp, (∅ : (sha2ExtSpec vp).QueryCache)) where
  revH _ _ _ _ h := by simp [Sha2SimState.init] at h
  revI _ _ _ _ h := by simp [Sha2SimState.init] at h
  blTl _ := by simp
  blDig _ h := by simp at h
  prInner _ h := by simp at h
  memoInner _ _ _ := by simp [Sha2SimState.init]

/-- The empty state of the simulated world shows the empty role cache. -/
theorem sha2View_init : sha2View (Sha2SimState.init vp, (∅ : (sha2ExtSpec vp).QueryCache)) = ∅ := by
  refine QueryCache.ext fun j => ?_
  refine (srcCache_apply_of_forall_not fun v hv => ?_).trans rfl
  rcases hv with h | h | h | h
  · simp at h
  · simp [Sha2SimState.init] at h
  · cases j <;> simp [Sha2BlkSrc] at h
  · cases j <;> simp [Sha2OutSrc] at h

/-- **A run of the role world is dominated by a run of the simulated world until bad**: every
event of the role world's run is at most the probability that the simulated world's run, read
through `sha2View`, shows it, or ends in a bad state. -/
theorem prEvent_simulateQ_sha2W1SubImpl_le {α : Type} (oa : OracleComp (sha2SubSpec vp) α)
    (P : α × (sha2RoleSpec vp).QueryCache → Prop) :
    Pr{let z ← (simulateQ (sha2W1SubImpl vp) oa).run ∅}[P z] ≤
      Pr{let z ← (simulateQ (sha2TImpl vp true) oa).run (Sha2SimState.init vp, ∅)}[
        P (z.1, sha2View z.2) ∨ sha2Bad z.2] := by
  have h := sha2TImpl_dominatedUntilBad.prEvent_simulateQ_run_le_map_or_bad sha2TImpl_preservesInv
    sha2TImpl_preservesBadInv oa (Sha2SimState.init vp, ∅) sha2Inv_init P
  rw [sha2View_init] at h
  exact h.trans (prEvent_mono_of_support _ _ _ fun z _ hz => hz.imp id And.left)

end SLHDSA.Security
