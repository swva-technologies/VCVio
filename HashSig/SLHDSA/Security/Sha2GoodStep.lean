/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Good

/-!
# The steps of the deferred SHA-2 world that keep a good state good

The steps of the deferred world that draw no fresh digest keep a good state good on every
outcome: the uniform draws, the signer, and the simulator at tweakable-hash and other strings, at
outer strings, and at `hmsg` strings that it answers from the memo or routes to a block.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}

/-! ## The outcomes of one query of a lazy random oracle -/

/-- A query of a lazy random oracle returns the cached answer with the cache unchanged, or a fresh
answer with the cache extended by it. -/
theorem mem_support_randomOracle_run_cases {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t, SampleableType (spec.Range t)] {t : ι} {c : spec.QueryCache}
    {z : spec.Range t × spec.QueryCache} (hz : z ∈ support ((spec.randomOracle t).run c)) :
    (c t = some z.1 ∧ z.2 = c) ∨ (c t = none ∧ z.2 = c.cacheQuery t z.1) := by
  rw [randomOracle.run_eq] at hz
  cases hct : c t with
  | some u =>
      rw [hct] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inl ⟨rfl, rfl⟩
  | none =>
      rw [hct] at hz
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact Or.inr ⟨rfl, rfl⟩

/-! ## The forms of the steps without extra queries -/

/-- A role step does not depend on the extra queries. -/
theorem sha2TImpl_false_role (j : Sha2Role vp) (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp false (.inr (.inr j))).run p = (sha2TImpl vp true (.inr (.inr j))).run p := rfl

/-- A signer step without the extra queries: the signer's answer, the simulator's state kept. -/
theorem sha2TImpl_false_sig (q : Sha2SigQuery vp)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp false (.inr (.inl q))).run p = (fun y => (y.1, (p.1, y.2))) <$>
      (simulateQ (sha2ExtSpec vp).romImpl (sha2SigBase vp q)).run p.2 := by
  rw [sha2TImpl_run_sig]
  simp only [Bool.false_eq_true, ite_false, pure_bind]

/-- The potential does not drop along a step of the deferred world. -/
theorem sha2Pot_le_of_mem_support_sha2DTImpl {t : (sha2SubSpec vp).Domain} {s : Sha2DState vp}
    {z : (sha2SubSpec vp).Range t × Sha2DState vp} (hz : z ∈ support ((sha2DTImpl vp t).run s)) :
    s.1.2 ≤ z.2.1.2 := by
  rw [sha2DTImpl_run, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [sha2TImpl_run, support_map] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  exact (OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching (z := w)
    uniformSampleImpl _ hw :)

/-! ## Good states across small changes -/

section Small

variable {ρ : Bytes vp.params.n} {st : Sha2SimState vp} {E : (sha2ExtSpec vp).QueryCache}
  {l : List (Sha2SigQuery vp)}

/-- In a state that keeps `Sha2DefInv`, the rest of a block waits only on a drawn digest. -/
theorem Sha2DefInv.tlDig (hinv : Sha2DefInv (st, E)) (i : Sha2BlkIdx vp)
    (h : (E (.inr (.inr (.inl i)))).isSome) : (E (.inl (sha2DigRole vp i.1))).isSome := by
  obtain ⟨d, -, hd, -⟩ := hinv.tlMemo i h
  change E (.inl (sha2DigRole vp i.1)) = some d at hd
  rw [hd]
  rfl

/-- A role the counts skip has no block or `PRF_msg` source. -/
theorem not_sha2BlkSrc_of_not_counted {j : Sha2Role vp} (hj : ¬Sha2Role.Counted vp j)
    (v : (sha2RoleSpec vp).Range j) : ¬Sha2BlkSrc E j v ∧ ¬Sha2OutSrc E j v := by
  cases j <;> simp_all [Sha2Role.Counted, Sha2BlkSrc, Sha2OutSrc]

/-- **A new answer at a role the counts skip** keeps a good state good. -/
theorem sha2Good_role_uncounted (hg : Sha2Good vp ρ ((st, E), l)) {j₀ : Sha2Role vp}
    (hj : ¬Sha2Role.Counted vp j₀) {u : (sha2RoleSpec vp).Range j₀}
    {E' : (sha2ExtSpec vp).QueryCache}
    (hE : (E (.inl j₀) = some u ∧ E' = E) ∨ (E (.inl j₀) = none ∧ E' = E.cacheQuery (.inl j₀) u))
    (l' : List (Sha2SigQuery vp)) (hl : ∀ q ∈ l', q ∈ l ∨ Sha2LogOk vp ρ E' q) :
    Sha2Good vp ρ ((st, E'), l') := by
  rcases hE with ⟨-, rfl⟩ | ⟨h₀, rfl⟩
  · exact ⟨hg.bad, hg.inv, hg.haz, fun q hq => (hl q hq).elim (hg.log q) id⟩
  have hle : E ≤ E.cacheQuery (.inl j₀) u := QueryCache.le_cacheQuery _ h₀
  have hcnt : ∀ j, Sha2Role.Counted vp j →
      (E.cacheQuery (.inl j₀) u) (.inl j) = E (.inl j) := fun j hj' =>
    QueryCache.cacheQuery_of_ne _ _ (by rintro ⟨⟩; exact hj hj')
  refine ⟨?_, hg.inv.of_le hle hcnt fun i => QueryCache.cacheQuery_of_ne _ _ (by simp),
    fun h => hg.haz ((sha2Hazard_congr hcnt).1 h),
    fun q hq => (hl q hq).elim (fun hq => (hg.log q hq).mono hle) id⟩
  refine not_sha2Bad_of_src_add (sha2Src_role_add_of u rfl h₀ (hg.inv.tlDig)
    (fun k o msg h => absurd (h ▸ trivial) hj)) hg.bad fun v hv => ?_
  rcases hv with hv | hv | hv | hv
  · simp [h₀] at hv
  · rcases hg.inv.memoSrc j₀ v hv with h | h | h
    · simp [h₀] at h
    · exact (not_sha2BlkSrc_of_not_counted hj v).1 h
    · exact (not_sha2BlkSrc_of_not_counted hj v).2 h
  · exact (not_sha2BlkSrc_of_not_counted hj v).1 hv
  · exact (not_sha2BlkSrc_of_not_counted hj v).2 hv

/-- **A new part of a block** whose rest is not drawn keeps a good state good. -/
theorem sha2Good_bl' (hg : Sha2Good vp ρ ((st, E), l)) {i : Sha2BlkIdx vp}
    {a : Bytes (sha2SliceLen vp i.2)} (h₀ : E (.inr (.inl i)) = none)
    (l' : List (Sha2SigQuery vp))
    (hl : ∀ q ∈ l', q ∈ l ∨ Sha2LogOk vp ρ (E.cacheQuery (.inr (.inl i)) a) q) :
    Sha2Good vp ρ ((st, E.cacheQuery (.inr (.inl i)) a), l') := by
  have hle : E ≤ E.cacheQuery (.inr (.inl i)) a := QueryCache.le_cacheQuery _ h₀
  have hcnt : ∀ j, Sha2Role.Counted vp j →
      (E.cacheQuery (.inr (.inl i)) a) (.inl j) = E (.inl j) := fun j _ =>
    QueryCache.cacheQuery_of_ne _ _ (by simp)
  have htl : E (.inr (.inr (.inl i))) = none := by
    by_contra h
    have := hg.inv.tlBl i (Option.ne_none_iff_isSome.1 h)
    simp [h₀] at this
  refine ⟨fun hb => hg.bad ?_, hg.inv.of_le hle hcnt fun i => QueryCache.cacheQuery_of_ne _ _
    (by simp), fun h => hg.haz ((sha2Hazard_congr hcnt).1 h),
    fun q hq => (hl q hq).elim (fun hq => (hg.log q hq).mono hle) id⟩
  obtain ⟨j, v, v', hv, hv', hne⟩ := hb
  exact ⟨j, v, v', (sha2Src_bl_add_of_tl_none a htl j v).1 hv,
    (sha2Src_bl_add_of_tl_none a htl j v').1 hv', hne⟩

/-- **A new part of a block** keeps a good state good, with a block query at the root logged. -/
theorem sha2Good_bl (hg : Sha2Good vp ρ ((st, E), l)) {x : Sha2HmsgIn vp} {c : ℕ}
    (hc : c < sha2MgfBlocks vp) (hx : x.2.2.1 = ρ) {a : Bytes (sha2SliceLen vp c)}
    {E' : (sha2ExtSpec vp).QueryCache}
    (hE : (E (.inr (.inl (x, c))) = some a ∧ E' = E) ∨
      (E (.inr (.inl (x, c))) = none ∧ E' = E.cacheQuery (.inr (.inl (x, c))) a)) :
    Sha2Good vp ρ ((st, E'), l ++ [.blk x c hc]) := by
  have hsome : (E' (.inr (.inl (x, c)))).isSome := by
    rcases hE with ⟨h, rfl⟩ | ⟨-, rfl⟩
    · simp [h]
    · simp [QueryCache.cacheQuery_self]
  have hl : ∀ q ∈ l ++ [.blk x c hc], q ∈ l ∨ Sha2LogOk vp ρ E' q := fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · exact Or.inl hq
    · obtain rfl := List.mem_singleton.1 hq
      exact Or.inr ⟨hx, hsome⟩
  rcases hE with ⟨-, rfl⟩ | ⟨h₀, rfl⟩
  · exact ⟨hg.bad, hg.inv, hg.haz, fun q hq => (hl q hq).elim (hg.log q) id⟩
  · exact sha2Good_bl' hg h₀ _ hl

/-- In a good state, no source sits at the outer string of an inner digest whose `PRF_msg` value is
not drawn. -/
theorem not_sha2Src_outer (hg : Sha2Good vp ρ ((st, E), l)) {k o : Bytes vp.params.n}
    {msg : List Byte} {e : Bytes (sha2Dl vp)} (he : E (.inl (.inner k o msg)) = some e)
    (hpr : E (.inr (.inr (.inr ⟨k, o, msg⟩))) = none) (v : Bytes vp.params.n) :
    ¬Sha2Src (st, E) (.outer k e) v := by
  have hout : E (.inl (.outer k e)) = none := by
    by_contra h
    exact hg.haz (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨k, o, msg, e, he, Option.ne_none_iff_isSome.1 h⟩))))
  have hos : ∀ v, ¬Sha2OutSrc E (.outer k e) v := by
    rintro v ⟨o', msg', he', hp'⟩
    by_cases heq : (o', msg') = (o, msg)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [hpr] at hp'
      cases hp'
    · exact hg.haz (Or.inr (Or.inr (Or.inl ⟨k, o', o, msg', msg, e, heq, he', he⟩)))
  rintro (hv | hv | hv | hv)
  · rw [hout] at hv
    cases hv
  · rcases hg.inv.memoSrc (.outer k e) v hv with h | h | h
    · rw [hout] at h
      cases h
    · exact h.elim
    · exact hos v h
  · exact hv.elim
  · exact hos v hv

/-- **A new `PRF_msg` value** keeps a good state good. -/
theorem sha2Good_pr (hg : Sha2Good vp ρ ((st, E), l)) {y : Sha2PrfIn vp}
    {w : Bytes vp.params.n} {E' : (sha2ExtSpec vp).QueryCache}
    (hE : (E (.inr (.inr (.inr y))) = some w ∧ E' = E) ∨
      (E (.inr (.inr (.inr y))) = none ∧ E' = E.cacheQuery (.inr (.inr (.inr y))) w))
    (l' : List (Sha2SigQuery vp)) (hl : ∀ q ∈ l', q ∈ l ∨ Sha2LogOk vp ρ E' q) :
    Sha2Good vp ρ ((st, E'), l') := by
  rcases hE with ⟨-, rfl⟩ | ⟨h₀, rfl⟩
  · exact ⟨hg.bad, hg.inv, hg.haz, fun q hq => (hl q hq).elim (hg.log q) id⟩
  have hle : E ≤ E.cacheQuery (.inr (.inr (.inr y))) w := QueryCache.le_cacheQuery _ h₀
  have hcnt : ∀ j, Sha2Role.Counted vp j →
      (E.cacheQuery (.inr (.inr (.inr y))) w) (.inl j) = E (.inl j) := fun j _ =>
    QueryCache.cacheQuery_of_ne _ _ (by simp)
  refine ⟨?_, hg.inv.of_le hle hcnt fun i => QueryCache.cacheQuery_of_ne _ _ (by simp),
    fun h => hg.haz ((sha2Hazard_congr hcnt).1 h),
    fun q hq => (hl q hq).elim (fun hq => (hg.log q hq).mono hle) id⟩
  obtain ⟨k, o, msg⟩ := y
  cases hin : E (.inl (.inner k o msg)) with
  | none =>
      rintro ⟨j, v, v', hv, hv', hne⟩
      exact hg.bad ⟨j, v, v', (sha2Src_pr_add_of_inner_none w hin j v).1 hv,
        (sha2Src_pr_add_of_inner_none w hin j v').1 hv', hne⟩
  | some e =>
      exact not_sha2Bad_of_src_add (sha2Src_pr_add (y := ⟨k, o, msg⟩) w h₀ hin) hg.bad
        (not_sha2Src_outer hg hin h₀)

/-- **A new memo entry that agrees with a source** keeps a good state good. -/
theorem sha2Good_memo_add_of_src (hg : Sha2Good vp ρ ((st, E), l)) {j₀ : Sha2Role vp}
    {u : (sha2RoleSpec vp).Range j₀} (hm : st.memo j₀ = none)
    (hsrc : E (.inl j₀) = some u ∨ Sha2BlkSrc E j₀ u ∨ Sha2OutSrc E j₀ u)
    (hj : ∀ k o msg, j₀ ≠ .inner k o msg) :
    Sha2Good vp ρ ((sha2MemoUpd st j₀ u, E), l) := by
  refine ⟨?_, hg.inv.memo_add hm hsrc hj, hg.haz, hg.log⟩
  have hu : Sha2Src (st, E) j₀ u := by
    rcases hsrc with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  refine not_sha2Bad_of_src_sub (fun j v => (⟨j, v⟩ : (j : Sha2Role vp) × _) = ⟨j₀, u⟩)
    (fun j v h => (sha2Src_memo_add (st := st) (st' := sha2MemoUpd st j₀ u) u rfl hm j v).1 h)
    hg.bad (fun j v v' h hv' => ?_) (fun j v v' h h' => ?_)
  · cases h
    by_contra hne
    exact hg.bad ⟨j₀, u, v', hu, hv', hne⟩
  · cases h
    cases h'
    rfl

/-- A new answer at an outer string makes a hazard only through an inner digest at it. -/
theorem sha2Hazard_cacheQuery_outer {k : Bytes vp.params.n} {e : Bytes (sha2Dl vp)}
    (v : Bytes vp.params.n) (h : Sha2Hazard vp ρ (E.cacheQuery (.inl (.outer k e)) v)) :
    Sha2Hazard vp ρ E ∨ ∃ o msg, E (.inl (.inner k o msg)) = some e := by
  have hh : ∀ r s rest, (E.cacheQuery (.inl (.outer k e)) v) (.inl (.hmsg r s rest)) =
      E (.inl (.hmsg r s rest)) := fun _ _ _ => QueryCache.cacheQuery_of_ne _ _ (by simp)
  have hi : ∀ k' o msg, (E.cacheQuery (.inl (.outer k e)) v) (.inl (.inner k' o msg)) =
      E (.inl (.inner k' o msg)) := fun _ _ _ => QueryCache.cacheQuery_of_ne _ _ (by simp)
  simp only [Sha2Hazard, Sha2DigColl, Sha2BlkHit, Sha2InnerColl, Sha2RootHit, sha2DigRole,
    sha2BlkRole, hh, hi] at h
  rcases h with h | h | h | ⟨k', o, msg, e', he', ho⟩ | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · rw [hi] at he'
    by_cases hke : (k', e') = (k, e)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hke
      exact Or.inr ⟨o, msg, he'⟩
    · have hne : (Sum.inl (Sha2Role.outer k' e') : (sha2ExtSpec vp).Domain) ≠
          .inl (.outer k e) := by simpa using hke
      rw [show (E.cacheQuery (.inl (.outer k e)) v) (.inl (.outer k' e')) =
        E (.inl (.outer k' e')) from QueryCache.cacheQuery_of_ne _ _ hne] at ho
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨k', o, msg, e', he', ho⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- **A new answer at an outer string the simulator holds no inner digest for** keeps a good
state good. -/
theorem sha2Good_role_outer (hg : Sha2Good vp ρ ((st, E), l)) {k : Bytes vp.params.n}
    {e : Bytes (sha2Dl vp)} (hr : st.revI (k, e) = none) (h₀ : E (.inl (.outer k e)) = none)
    (v : Bytes vp.params.n) : Sha2Good vp ρ ((st, E.cacheQuery (.inl (.outer k e)) v), l) := by
  have hle : E ≤ E.cacheQuery (.inl (.outer k e)) v := QueryCache.le_cacheQuery _ h₀
  have hnoin : ∀ o msg, E (.inl (.inner k o msg)) ≠ some e := fun o msg h => by
    have := hg.inv.innerRevI k o msg e h
    rw [hr] at this
    cases this
  refine ⟨?_, hg.inv.of_le' hle (fun _ _ _ => QueryCache.cacheQuery_of_ne _ _ (by simp))
    (fun _ _ _ => QueryCache.cacheQuery_of_ne _ _ (by simp))
    (fun _ => QueryCache.cacheQuery_of_ne _ _ (by simp)), fun h => ?_,
    fun q hq => (hg.log q hq).mono hle⟩
  · refine not_sha2Bad_of_src_add (sha2Src_role_add_of (j₀ := .outer k e) v rfl h₀
      hg.inv.tlDig (fun _ _ _ h => by cases h)) hg.bad fun w hw => ?_
    have hos : ¬Sha2OutSrc E (.outer k e) w := fun ⟨o, msg, he, _⟩ => hnoin o msg he
    rcases hw with hw | hw | hw | hw
    · simp [h₀] at hw
    · rcases hg.inv.memoSrc (.outer k e) w hw with h | h | h
      · simp [h₀] at h
      · exact h.elim
      · exact hos h
    · exact hw.elim
    · exact hos hw
  · rcases sha2Hazard_cacheQuery_outer v h with h | ⟨o, msg, he⟩
    · exact hg.haz h
    · exact hnoin o msg he

/-- **The simulator's step at an MGF1 string it routes** keeps a good state good: the part of the
block, then its rest, recorded in the memo. -/
theorem sha2Good_sim_route (hg : Sha2Good vp ρ ((st, E), l)) {x : Sha2HmsgIn vp}
    {d : Bytes (sha2Dl vp)} {c : ℕ} (hm : st.memo (sha2BlkRole vp x d c) = none)
    (hx : st.revH (x.1, x.2.1, d) = some x) (hc : c < sha2MgfBlocks vp)
    {a : Bytes (sha2SliceLen vp c)} {b : Bytes (sha2Dl vp - sha2SliceLen vp c)}
    {E₁ E₂ : (sha2ExtSpec vp).QueryCache}
    (h₁ : (E (.inr (.inl (x, c))) = some a ∧ E₁ = E) ∨
      (E (.inr (.inl (x, c))) = none ∧ E₁ = E.cacheQuery (.inr (.inl (x, c))) a))
    (h₂ : (E₁ (.inr (.inr (.inl (x, c)))) = some b ∧ E₂ = E₁) ∨
      (E₁ (.inr (.inr (.inl (x, c)))) = none ∧ E₂ = E₁.cacheQuery (.inr (.inr (.inl (x, c)))) b)) :
    Sha2Good vp ρ ((sha2MemoUpd st (sha2BlkRole vp x d c) (sha2BlkVal vp a b), E₂), l) := by
  obtain ⟨-, -, hd⟩ := hg.inv.revH _ _ d x hx
  -- The rest of the block was not drawn: its memo entry would answer the string.
  have hE1 : ∀ i, E₁ (.inr (.inr (.inl i))) = E (.inr (.inr (.inl i))) := fun i => by
    rcases h₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rfl
    · exact QueryCache.cacheQuery_of_ne _ _ (by simp)
  have htl : E₁ (.inr (.inr (.inl (x, c)))) = none := by
    rw [hE1]
    by_contra h
    obtain ⟨d', -, hd', hm'⟩ := hg.inv.tlMemo (x, c) (Option.ne_none_iff_isSome.1 h)
    change E (.inl (sha2DigRole vp x)) = some d' at hd'
    obtain rfl := Option.some.inj (hd'.symm.trans hd)
    change (st.memo (sha2BlkRole vp x d' c)).isSome at hm'
    rw [hm] at hm'
    cases hm'
  rcases h₂ with ⟨h, -⟩ | ⟨-, rfl⟩
  · rw [htl] at h
    cases h
  have hg₁ : Sha2Good vp ρ ((st, E₁), l) := by
    rcases h₁ with ⟨-, rfl⟩ | ⟨h₀, rfl⟩
    · exact hg
    · exact sha2Good_bl' hg h₀ l fun q hq => Or.inl hq
  have hle₁ : E ≤ E₁ := by
    rcases h₁ with ⟨-, rfl⟩ | ⟨h₀, rfl⟩
    · exact le_rfl
    · exact QueryCache.le_cacheQuery _ h₀
  have hbl : E₁ (.inr (.inl (x, c))) = some a := by
    rcases h₁ with ⟨h, rfl⟩ | ⟨-, rfl⟩
    · exact h
    · exact QueryCache.cacheQuery_self _ _ _
  have hd₁ : E₁ (.inl (sha2DigRole vp x)) = some d := hle₁ hd
  set E₂ := E₁.cacheQuery (.inr (.inr (.inl (x, c)))) b with hE₂
  have hle₂ : E₁ ≤ E₂ := QueryCache.le_cacheQuery _ htl
  have hcnt : ∀ j, Sha2Role.Counted vp j → E₂ (.inl j) = E₁ (.inl j) := fun j _ =>
    QueryCache.cacheQuery_of_ne _ _ (by simp)
  set j₀ := sha2BlkRole vp x d c with hj₀
  set v₀ : (sha2RoleSpec vp).Range j₀ := sha2BlkVal vp a b with hv₀
  have hsrc : ∀ j v, Sha2Src (sha2MemoUpd st j₀ v₀, E₂) j v ↔ Sha2Src (st, E₁) j v ∨
      (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨j₀, v₀⟩ := fun j v => by
    rw [sha2Src_memo_add (st := st) (E := E₂) v₀ rfl hm j v,
      sha2Src_tl_add hc b htl hbl hd₁ j v]
    tauto
  have hnone : ∀ v, ¬Sha2Src (st, E₁) j₀ v := by
    intro v hv
    have hnoE : E₁ (.inl j₀) = none := by
      by_contra h
      exact hg₁.haz (Or.inr (Or.inl ⟨x, d, c, hc, hd₁, Option.ne_none_iff_isSome.1 h⟩))
    have hnoB : ∀ v, ¬Sha2BlkSrc E₁ j₀ v := by
      rintro v ⟨x', c', d', a', b', h1, h2, -, hr', hd', -, hb', -⟩
      obtain ⟨d'', -, hd'', hm''⟩ := hg₁.inv.tlMemo (x', c') (by simp [hb'])
      change E₁ (.inl (sha2DigRole vp x')) = some d'' at hd''
      obtain rfl := Option.some.inj (hd''.symm.trans hd')
      change (st.memo (sha2BlkRole vp x' d'' c')).isSome at hm''
      have hj' : sha2BlkRole vp x' d'' c' = j₀ := by
        simp only [hj₀, sha2BlkRole, h1, h2, ← hr']
      rw [hj', hm] at hm''
      cases hm''
    rcases hv with hv | hv | hv | hv
    · rw [hnoE] at hv
      cases hv
    · rw [hm] at hv
      cases hv
    · exact hnoB v hv
    · exact hv.elim
  refine ⟨not_sha2Bad_of_src_add hsrc hg₁.bad hnone, ?_,
    fun h => hg₁.haz ((sha2Hazard_congr hcnt).1 h), fun q hq => (hg₁.log q hq).mono hle₂⟩
  have hinv := hg₁.inv
  have hmemo : ∀ j w, st.memo j = some w → (sha2MemoUpd st j₀ v₀).memo j = some w :=
    fun j w h => cacheQuery_apply_of_some_of_none hm v₀ h
  exact {
    revH := fun r' s' d' x' h => by
      obtain ⟨h1, h2, h3⟩ := hinv.revH r' s' d' x' h
      exact ⟨h1, h2, hle₂ h3⟩
    revI := fun k e o msg h => hle₂ (hinv.revI k e o msg h)
    tlBl := fun i h => by
      by_cases hi : i = (x, c)
      · subst hi
        exact (Option.isSome_iff_exists.2 ⟨a, hle₂ hbl⟩)
      · have h' : (E₁ (.inr (.inr (.inl i)))).isSome := by
          rwa [show E₂ (.inr (.inr (.inl i))) = E₁ (.inr (.inr (.inl i))) from
            QueryCache.cacheQuery_of_ne _ _ (by simpa using hi)] at h
        obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (hinv.tlBl i h')
        exact Option.isSome_iff_exists.2 ⟨a', hle₂ ha'⟩
    tlMemo := fun i h => by
      by_cases hi : i = (x, c)
      · subst hi
        refine ⟨d, hc, hle₂ hd₁, ?_⟩
        exact Option.isSome_iff_exists.2 ⟨v₀, QueryCache.cacheQuery_self _ _ _⟩
      · have h' : (E₁ (.inr (.inr (.inl i)))).isSome := by
          rwa [show E₂ (.inr (.inr (.inl i))) = E₁ (.inr (.inr (.inl i))) from
            QueryCache.cacheQuery_of_ne _ _ (by simpa using hi)] at h
        obtain ⟨d', hc', hd', hm'⟩ := hinv.tlMemo i h'
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hm'
        exact ⟨d', hc', hle₂ hd', Option.isSome_iff_exists.2 ⟨w, hmemo _ w hw⟩⟩
    memoSrc := fun j v h => by
      change st.memo.cacheQuery j₀ v₀ j = some v at h
      rcases (cacheQuery_eq_some_iff_of_none hm v₀ j v).1 h with h | h
      · rcases hinv.memoSrc j v h with h | h | h
        · exact Or.inl (hle₂ h)
        · exact Or.inr (Or.inl (sha2BlkSrc_mono hle₂ h))
        · exact Or.inr (Or.inr (sha2OutSrc_mono hle₂ h))
      · cases h
        exact Or.inr (Or.inl ⟨x, c, d, a, b, rfl, rfl, hc, rfl, hle₂ hd₁,
          hle₂ hbl, QueryCache.cacheQuery_self _ _ _, rfl⟩)
    memoInner := fun k o msg => by
      change st.memo.cacheQuery j₀ v₀ (.inner k o msg) = none
      rw [QueryCache.cacheQuery_of_ne _ _ (by simp [hj₀, sha2BlkRole])]
      exact hinv.memoInner k o msg
    digRevH := fun r' s' rest' v h hn => by
      rw [hcnt (.hmsg r' s' rest') trivial] at h
      exact hinv.digRevH r' s' rest' v h hn
    innerRevI := fun k o msg e h => by
      rw [hcnt (.inner k o msg) trivial] at h
      exact hinv.innerRevI k o msg e h }

/-- A new inner digest makes a hazard only by meeting another inner digest under its key or an
outer string holding an answer. -/
theorem sha2Hazard_cacheQuery_inner {k o : Bytes vp.params.n} {msg : List Byte}
    (h₀ : E (.inl (.inner k o msg)) = none) (u : (sha2RoleSpec vp).Range (.inner k o msg))
    (h : Sha2Hazard vp ρ (E.cacheQuery (.inl (.inner k o msg)) u)) :
    Sha2Hazard vp ρ E ∨ (∃ o' msg', E (.inl (.inner k o' msg')) = some u) ∨
      (E (.inl (.outer k u))).isSome := by
  have hh : ∀ r s rest, (E.cacheQuery (.inl (.inner k o msg)) u) (.inl (.hmsg r s rest)) =
      E (.inl (.hmsg r s rest)) := fun _ _ _ => QueryCache.cacheQuery_of_ne _ _ (by simp)
  have ho : ∀ k' e, (E.cacheQuery (.inl (.inner k o msg)) u) (.inl (.outer k' e)) =
      E (.inl (.outer k' e)) := fun _ _ => QueryCache.cacheQuery_of_ne _ _ (by simp)
  have hi : ∀ {k' o' msg' e}, (E.cacheQuery (.inl (.inner k o msg)) u) (.inl (.inner k' o' msg'))
      = some e → (k' = k ∧ o' = o ∧ msg' = msg ∧ e = u) ∨ E (.inl (.inner k' o' msg')) = some e :=
    fun {k' o' msg' e} h' => by
      rcases (cacheQuery_eq_some_iff_of_none h₀ u _ e).1 h' with h' | h'
      · exact Or.inr h'
      · simp only [Sigma.mk.injEq, Sum.inl.injEq, Sha2Role.inner.injEq] at h'
        obtain ⟨⟨rfl, rfl, rfl⟩, h'⟩ := h'
        exact Or.inl ⟨rfl, rfl, rfl, eq_of_heq h'⟩
  simp only [Sha2Hazard, Sha2DigColl, Sha2BlkHit, Sha2RootHit, sha2DigRole, sha2BlkRole,
    hh] at h
  rcases h with h | h | ⟨k', o₁, o₂, m₁, m₂, e, hne, h₁, h₂⟩ | ⟨k', o', msg', e, he, hout⟩ | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · rcases hi h₁ with ⟨rfl, rfl, rfl, rfl⟩ | h₁'
    · rcases hi h₂ with ⟨-, rfl, rfl, -⟩ | h₂'
      · exact absurd rfl hne
      · exact Or.inr (Or.inl ⟨o₂, m₂, h₂'⟩)
    rcases hi h₂ with ⟨rfl, rfl, rfl, rfl⟩ | h₂'
    · exact Or.inr (Or.inl ⟨o₁, m₁, h₁'⟩)
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨k', o₁, o₂, m₁, m₂, e, hne, h₁', h₂'⟩)))
  · rw [ho] at hout
    rcases hi he with ⟨rfl, rfl, rfl, rfl⟩ | he
    · exact Or.inr (Or.inr hout)
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨k', o', msg', e, he, hout⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- **A fresh inner digest** that meets no other inner digest under its key and no outer string
holding an answer keeps a good state good. -/
theorem sha2Good_sim_inner_fresh (hg : Sha2Good vp ρ ((st, E), l)) {k o : Bytes vp.params.n}
    {msg : List Byte} (h₀ : E (.inl (.inner k o msg)) = none)
    (u : (sha2RoleSpec vp).Range (.inner k o msg))
    (hcoll : ∀ o' msg', E (.inl (.inner k o' msg')) ≠ some u)
    (hout : E (.inl (.outer k u)) = none) :
    Sha2Good vp ρ ((sha2RevIUpd st k o msg u, E.cacheQuery (.inl (.inner k o msg)) u), l) := by
  set E' := E.cacheQuery (.inl (.inner k o msg)) u with hE'
  have hle : E ≤ E' := QueryCache.le_cacheQuery _ h₀
  have hrI : st.revI (k, u) = none := by
    rcases h : st.revI (k, u) with _ | ⟨o', msg'⟩
    · rfl
    · exact absurd (hg.inv.revI k u o' msg' h) (hcoll o' msg')
  have hst : sha2RevIUpd st k o msg u =
      { st with revI := Function.update st.revI (k, u) (some (o, msg)) } := by
    simp [sha2RevIUpd, hrI]
  have hmemo : (sha2RevIUpd st k o msg u).memo = st.memo := by rw [hst]
  have hold : ∀ j v, Sha2Src (st, E) j v → Sha2Src (st, E) j v := fun _ _ h => h
  clear hold
  -- The old sources at the inner string and at the outer string at `u`.
  have hnoInner : ∀ v, ¬Sha2Src (st, E) (.inner k o msg) v := by
    rintro v (hv | hv | hv | hv)
    · rw [h₀] at hv
      cases hv
    · rw [hg.inv.memoInner] at hv
      cases hv
    · exact hv.elim
    · exact hv.elim
  have hnoOuter : ∀ v, ¬Sha2Src (st, E) (.outer k u) v := by
    have hos : ∀ v, ¬Sha2OutSrc E (.outer k u) v := fun v ⟨o', msg', he, _⟩ => hcoll o' msg' he
    rintro v (hv | hv | hv | hv)
    · rw [hout] at hv
      cases hv
    · rcases hg.inv.memoSrc (.outer k u) v hv with h | h | h
      · rw [hout] at h
        cases h
      · exact h.elim
      · exact hos v h
    · exact hv.elim
    · exact hos v hv
  have hbad : ¬sha2Bad (sha2RevIUpd st k o msg u, E') := by
    cases hpr : E (.inr (.inr (.inr ⟨k, o, msg⟩))) with
    | none =>
        exact not_sha2Bad_of_src_add (sha2Src_role_add_of u hmemo h₀ hg.inv.tlDig
          (fun k' o' msg' h => by cases h; exact hpr)) hg.bad hnoInner
    | some w =>
        refine not_sha2Bad_of_src_sub (fun j v =>
          (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨.inner k o msg, u⟩ ∨
            (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨.outer k u, w⟩)
          (fun j v h => ?_) hg.bad (fun j v v' h hv' => ?_) (fun j v v' h h' => ?_)
        · rcases (sha2Src_inner_add_of_pr u hmemo h₀ hg.inv.tlDig hpr j v).1 h with h | h
          · exact Or.inl h
          · exact Or.inr h
        · rcases h with h | h <;> cases h
          · exact absurd hv' (hnoInner v')
          · exact absurd hv' (hnoOuter v')
        · rcases h with h | h <;> rcases h' with h' | h' <;> cases h <;> cases h' <;> rfl
  refine ⟨hbad, ?_, ?_, fun q hq => (hg.log q hq).mono hle⟩
  · exact {
      revH := fun r s d x h => by
        rw [hst] at h
        obtain ⟨h1, h2, h3⟩ := hg.inv.revH r s d x h
        exact ⟨h1, h2, hle h3⟩
      revI := fun k' e o' msg' h => by
        rw [hst] at h
        change Function.update st.revI (k, u) (some (o, msg)) (k', e) = some (o', msg') at h
        by_cases hke : (k', e) = (k, u)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hke
          rw [Function.update_self] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
          exact QueryCache.cacheQuery_self _ _ _
        · simp only [Function.update_apply] at h
          split_ifs at h with hc
          · exact absurd hc hke
          · exact hle (hg.inv.revI k' e o' msg' h)
      tlBl := fun i h => by
        rw [show E' (.inr (.inr (.inl i))) = E (.inr (.inr (.inl i))) from
          QueryCache.cacheQuery_of_ne _ _ (by simp)] at h
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hg.inv.tlBl i h)
        exact Option.isSome_iff_exists.2 ⟨a, hle ha⟩
      tlMemo := fun i h => by
        rw [show E' (.inr (.inr (.inl i))) = E (.inr (.inr (.inl i))) from
          QueryCache.cacheQuery_of_ne _ _ (by simp)] at h
        obtain ⟨d, hc, hd, hm⟩ := hg.inv.tlMemo i h
        exact ⟨d, hc, hle hd, by rw [hmemo]; exact hm⟩
      memoSrc := fun j v h => by
        rw [hmemo] at h
        rcases hg.inv.memoSrc j v h with h | h | h
        · exact Or.inl (hle h)
        · exact Or.inr (Or.inl (sha2BlkSrc_mono hle h))
        · exact Or.inr (Or.inr (sha2OutSrc_mono hle h))
      memoInner := fun k' o' msg' => by rw [hmemo]; exact hg.inv.memoInner k' o' msg'
      digRevH := fun r s rest v h hn => by
        rw [show E' (.inl (.hmsg r s rest)) = E (.inl (.hmsg r s rest)) from
          QueryCache.cacheQuery_of_ne _ _ (by simp)] at h
        rw [hst]
        exact hg.inv.digRevH r s rest v h hn
      innerRevI := fun k' o' msg' e h => by
        rw [hst]
        change (Function.update st.revI (k, u) (some (o, msg)) (k', e)).isSome
        simp only [Function.update_apply]
        split_ifs with hke
        · rfl
        · by_cases hi : (Sha2Role.inner k' o' msg' : Sha2Role vp) = .inner k o msg
          · obtain ⟨rfl, rfl, rfl⟩ := Sha2Role.inner.inj hi
            rw [hE', QueryCache.cacheQuery_self] at h
            exact absurd (by rw [Option.some.inj h]) hke
          · rw [show E' (.inl (.inner k' o' msg')) = E (.inl (.inner k' o' msg')) from
              QueryCache.cacheQuery_of_ne _ _ (by simpa using hi)] at h
            exact hg.inv.innerRevI k' o' msg' e h }
  · intro h
    rcases sha2Hazard_cacheQuery_inner h₀ u h with h | ⟨o', msg', h⟩ | h
    · exact hg.haz h
    · exact hcoll o' msg' h
    · rw [hout] at h
      cases h

/-- A new answer at an `hmsg` string makes a hazard only by meeting another digest under its seed,
by landing on an MGF1 string holding an answer, by being the MGF1 string of its own digest, by
beginning with the root, or by being the MGF1 string of a drawn digest. -/
theorem sha2Hazard_cacheQuery_hmsg {r s : Bytes vp.params.n} {rest : List Byte}
    (h₀ : E (.inl (.hmsg r s rest)) = none) (u : (sha2RoleSpec vp).Range (.hmsg r s rest))
    (h : Sha2Hazard vp ρ (E.cacheQuery (.inl (.hmsg r s rest)) u)) :
    Sha2Hazard vp ρ E ∨
      (vp.params.n ≤ rest.length ∧
        ((∃ rest', vp.params.n ≤ rest'.length ∧ E (.inl (.hmsg r s rest')) = some u) ∨
          (∃ c < sha2MgfBlocks vp, (E (.inl (.hmsg r s (u.toList ++ mgfCounter c)))).isSome) ∨
          (∃ c < sha2MgfBlocks vp, rest = u.toList ++ mgfCounter c) ∨
          u.toList.take vp.params.n = ρ.toList)) ∨
      (∃ (x : Sha2HmsgIn vp) (d : Bytes (sha2Dl vp)) (c : ℕ), c < sha2MgfBlocks vp ∧
        E (.inl (sha2DigRole vp x)) = some d ∧ sha2BlkRole vp x d c = .hmsg r s rest) := by
  set E' := E.cacheQuery (.inl (.hmsg r s rest)) u
  have hE : ∀ {j : Sha2Role vp} {v : (sha2RoleSpec vp).Range j}, E' (.inl j) = some v →
      E (.inl j) = some v ∨
        (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨.hmsg r s rest, u⟩ :=
    fun {j v} h => (cacheQuery_eq_some_iff_of_none h₀ u (.inl j) v).1 h |>.imp id fun h => by
      simp only [Sigma.mk.injEq, Sum.inl.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact (Sigma.ext rfl h)
  have hEs : ∀ {j : Sha2Role vp}, (E' (.inl j)).isSome → (E (.inl j)).isSome ∨ j = .hmsg r s rest :=
    fun {j} h => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
      rcases hE hv with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (congrArg Sigma.fst h)
  have hi : ∀ k o msg, E' (.inl (.inner k o msg)) = E (.inl (.inner k o msg)) :=
    fun _ _ _ => QueryCache.cacheQuery_of_ne _ _ (by simp)
  have ho : ∀ k e, E' (.inl (.outer k e)) = E (.inl (.outer k e)) :=
    fun _ _ => QueryCache.cacheQuery_of_ne _ _ (by simp)
  rcases h with ⟨r', s', rest₁, rest₂, d, hne, hl₁, hl₂, h₁, h₂⟩ | ⟨x, d, c, hc, hd, hb⟩ |
    h | ⟨k, o, msg, e, he, hout⟩ | ⟨r', s', rest', d, hl, hd, hρ⟩
  · rcases hE h₁ with h₁ | h₁ <;> rcases hE h₂ with h₂ | h₂
    · exact Or.inl (Or.inl ⟨r', s', rest₁, rest₂, d, hne, hl₁, hl₂, h₁, h₂⟩)
    · cases h₂
      exact Or.inr (Or.inl ⟨hl₂, Or.inl ⟨rest₁, hl₁, h₁⟩⟩)
    · cases h₁
      exact Or.inr (Or.inl ⟨hl₁, Or.inl ⟨rest₂, hl₂, h₂⟩⟩)
    · cases h₁
      cases h₂
      exact absurd rfl hne
  · rcases hE hd with hd | hd
    · rcases hEs hb with hb | hb
      · exact Or.inl (Or.inr (Or.inl ⟨x, d, c, hc, hd, hb⟩))
      · exact Or.inr (Or.inr ⟨x, d, c, hc, hd, hb⟩)
    · have hj := congrArg Sigma.fst hd
      have hv := eq_of_heq (Sigma.mk.inj_iff.1 hd).2
      have hn := le_length_of_sha2DigRole hj
      simp only [sha2DigRole, Sha2Role.hmsg.injEq] at hj
      obtain ⟨rfl, rfl, -⟩ := hj
      subst hv
      rcases hEs hb with hb | hb
      · exact Or.inr (Or.inl ⟨hn, Or.inr (Or.inl ⟨c, hc, hb⟩)⟩)
      · simp only [sha2BlkRole, Sha2Role.hmsg.injEq] at hb
        exact Or.inr (Or.inl ⟨hn, Or.inr (Or.inr (Or.inl ⟨c, hc, hb.2.2.symm⟩))⟩)
  · simp only [Sha2InnerColl, hi] at h
    exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · rw [hi] at he
    rw [ho] at hout
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, o, msg, e, he, hout⟩))))
  · rcases hE hd with hd | hd
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨r', s', rest', d, hl, hd, hρ⟩))))
    · have hj := congrArg Sigma.fst hd
      have hv := eq_of_heq (Sigma.mk.inj_iff.1 hd).2
      simp only [Sha2Role.hmsg.injEq] at hj
      obtain ⟨rfl, rfl, rfl⟩ := hj
      subst hv
      exact Or.inr (Or.inl ⟨hl, Or.inr (Or.inr (Or.inr hρ))⟩)

/-- **A fresh answer at an `hmsg` string the simulator neither holds nor routes** keeps a good
state good when, for a digest string, it meets no other digest under its seed, lands on no MGF1
string holding an answer, is not the MGF1 string of its own digest, and does not begin with the
root. -/
theorem sha2Good_sim_hmsg_fresh (hg : Sha2Good vp ρ ((st, E), l)) {r s : Bytes vp.params.n}
    {rest : List Byte} (hm : st.memo (.hmsg r s rest) = none)
    (hr : Sha2SimState.blockRoute vp st r s rest = none) (h₀ : E (.inl (.hmsg r s rest)) = none)
    (u : (sha2RoleSpec vp).Range (.hmsg r s rest))
    (hfire : vp.params.n ≤ rest.length →
      (∀ rest', vp.params.n ≤ rest'.length → E (.inl (.hmsg r s rest')) ≠ some u) ∧
      (∀ c < sha2MgfBlocks vp, E (.inl (.hmsg r s (u.toList ++ mgfCounter c))) = none) ∧
      (∀ c < sha2MgfBlocks vp, rest ≠ u.toList ++ mgfCounter c) ∧
      u.toList.take vp.params.n ≠ ρ.toList) :
    Sha2Good vp ρ ((sha2MemoUpd (sha2RevHUpd st r s rest u) (.hmsg r s rest) u,
      E.cacheQuery (.inl (.hmsg r s rest)) u), l) := by
  set E' := E.cacheQuery (.inl (.hmsg r s rest)) u with hE'
  set st₁ := sha2RevHUpd st r s rest u with hst₁
  have hle : E ≤ E' := QueryCache.le_cacheQuery _ h₀
  have hmemo₁ : st₁.memo = st.memo := sha2RevHUpd_memo st r s rest u
  -- No block of a drawn digest sits at this string: the simulator would route it.
  have hnoBlk : ∀ (x : Sha2HmsgIn vp) (d : Bytes (sha2Dl vp)) (c : ℕ), c < sha2MgfBlocks vp →
      E (.inl (sha2DigRole vp x)) = some d → sha2BlkRole vp x d c ≠ .hmsg r s rest := by
    intro x d c hc hd hj
    simp only [sha2BlkRole, Sha2Role.hmsg.injEq] at hj
    obtain ⟨rfl, rfl, rfl⟩ := hj
    have hrev := hg.inv.digRevH x.1 x.2.1 _ d hd (by simp)
    exact blockRoute_ne_none hc hrev hr
  -- The recorded digests: those before, and this one when it is a digest string.
  have hrevH : ∀ key x, st.revH key = some x → st₁.revH key = some x := by
    intro key x h
    rw [hst₁]
    unfold sha2RevHUpd
    split_ifs with hc
    · change Function.update st.revH (r, s, u) _ key = some x
      rw [Function.update_of_ne (fun hk => by rw [hk, hc.2] at h; cases h)]
      exact h
    · exact h
  have hrevHnew : vp.params.n ≤ rest.length →
      st₁.revH (r, s, u) = some (sha2DigParse vp r s rest) := by
    intro hn
    have hnone : st.revH (r, s, u) = none := by
      rcases h : st.revH (r, s, u) with _ | x
      · rfl
      · obtain ⟨h1, h2, h3⟩ := hg.inv.revH r s u x h
        have hl := le_length_of_sha2DigRole (vp := vp) (x := x) (r := x.1) (s := x.2.1)
          (rest := x.2.2.1.toList ++ x.2.2.2) rfl
        exact absurd (by rw [← h1, ← h2]; exact h3) ((hfire hn).1 _ hl)
    rw [hst₁]
    unfold sha2RevHUpd
    simp only [hn, hnone, and_self, ↓reduceIte]
    exact Function.update_self _ _ _
  have hmn : st₁.memo (.hmsg r s rest) = none := by rw [hmemo₁]; exact hm
  have hsrc : ∀ j v, Sha2Src (sha2MemoUpd st₁ (.hmsg r s rest) u, E') j v ↔
      Sha2Src (st, E) j v ∨
        (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨.hmsg r s rest, u⟩ :=
    fun j v => by
      rw [sha2Src_memo_add (st := st₁) (E := E') u rfl hmn j v,
        sha2Src_role_add_of (st := st) u hmemo₁ h₀ hg.inv.tlDig (fun _ _ _ h => by cases h) j v]
      tauto
  have hnone : ∀ v, ¬Sha2Src (st, E) (.hmsg r s rest) v := by
    rintro v (hv | hv | hv | hv)
    · rw [h₀] at hv
      cases hv
    · rw [hm] at hv
      cases hv
    · obtain ⟨x, c, d, a, b, h1, h2, hc, hrest, hd, -, -, -⟩ := hv
      exact hnoBlk x d c hc hd (by simp only [sha2BlkRole, h1, h2, hrest])
    · exact hv.elim
  refine ⟨not_sha2Bad_of_src_add hsrc hg.bad hnone, ?_, fun h => ?_,
    fun q hq => (hg.log q hq).mono hle⟩
  · have hmemo : ∀ j w, st.memo j = some w →
        (sha2MemoUpd st₁ (.hmsg r s rest) u).memo j = some w := fun j w h => by
      change st₁.memo.cacheQuery _ u j = some w
      rw [hmemo₁]
      exact cacheQuery_apply_of_some_of_none hm u h
    have htl : ∀ i, E' (.inr (.inr (.inl i))) = E (.inr (.inr (.inl i))) := fun i =>
      QueryCache.cacheQuery_of_ne _ _ (by simp)
    exact {
      revH := fun r' s' d x h => by
        rcases sha2RevHUpd_revH (st := st) h with h | ⟨hk, rfl, hn⟩
        · obtain ⟨h1, h2, h3⟩ := hg.inv.revH r' s' d x h
          exact ⟨h1, h2, hle h3⟩
        · obtain ⟨rfl, hsd⟩ := Prod.mk.inj hk
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsd
          refine ⟨rfl, rfl, ?_⟩
          have hX : (bytesOfList vp.params.n rest).toList ++ rest.drop vp.params.n = rest := by
            rw [toList_bytesOfList_of_le hn, List.take_append_drop]
          simp only [sha2DigRole, sha2DigParse]
          rw [hX]
          exact QueryCache.cacheQuery_self _ _ _
      revI := fun k e o msg h => by
        change st₁.revI (k, e) = some (o, msg) at h
        rw [show st₁.revI = st.revI from sha2RevHUpd_revI st r s rest u] at h
        exact hle (hg.inv.revI k e o msg h)
      tlBl := fun i h => by
        rw [htl] at h
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hg.inv.tlBl i h)
        exact Option.isSome_iff_exists.2 ⟨a, hle ha⟩
      tlMemo := fun i h => by
        rw [htl] at h
        obtain ⟨d, hc, hd, hm'⟩ := hg.inv.tlMemo i h
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hm'
        exact ⟨d, hc, hle hd, Option.isSome_iff_exists.2 ⟨w, hmemo _ w hw⟩⟩
      memoSrc := fun j v h => by
        change st₁.memo.cacheQuery _ u j = some v at h
        rcases (cacheQuery_eq_some_iff_of_none hmn u j v).1 h with h | h
        · rw [hmemo₁] at h
          rcases hg.inv.memoSrc j v h with h | h | h
          · exact Or.inl (hle h)
          · exact Or.inr (Or.inl (sha2BlkSrc_mono hle h))
          · exact Or.inr (Or.inr (sha2OutSrc_mono hle h))
        · cases h
          exact Or.inl (QueryCache.cacheQuery_self _ _ _)
      memoInner := fun k o msg => by
        change st₁.memo.cacheQuery _ u (.inner k o msg) = none
        rw [QueryCache.cacheQuery_of_ne _ _ (by simp), hmemo₁]
        exact hg.inv.memoInner k o msg
      digRevH := fun r' s' rest' v h hn => by
        rcases (cacheQuery_eq_some_iff_of_none h₀ u (.inl (.hmsg r' s' rest')) v).1 h with h | h
        · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hg.inv.digRevH r' s' rest' v h hn)
          exact Option.isSome_iff_exists.2 ⟨x, hrevH _ x hx⟩
        · simp only [Sigma.mk.injEq, Sum.inl.injEq, Sha2Role.hmsg.injEq] at h
          obtain ⟨⟨rfl, rfl, rfl⟩, h⟩ := h
          obtain rfl := eq_of_heq h
          exact Option.isSome_iff_exists.2 ⟨_, hrevHnew hn⟩
      innerRevI := fun k o msg e h => by
        rw [show E' (.inl (.inner k o msg)) = E (.inl (.inner k o msg)) from
          QueryCache.cacheQuery_of_ne _ _ (by simp)] at h
        change (st₁.revI (k, e)).isSome
        rw [show st₁.revI = st.revI from sha2RevHUpd_revI st r s rest u]
        exact hg.inv.innerRevI k o msg e h }
  · rcases sha2Hazard_cacheQuery_hmsg h₀ u h with h | ⟨hn, h⟩ | ⟨x, d, c, hc, hd, hj⟩
    · exact hg.haz h
    · obtain ⟨h1, h2, h3, h4⟩ := hfire hn
      rcases h with ⟨rest', hl, h⟩ | ⟨c, hc, h⟩ | ⟨c, hc, h⟩ | h
      · exact h1 rest' hl h
      · rw [h2 c hc] at h
        cases h
      · exact h3 c hc h
      · exact h4 h
    · exact hnoBlk x d c hc hd hj

end Small

end SLHDSA.Security
