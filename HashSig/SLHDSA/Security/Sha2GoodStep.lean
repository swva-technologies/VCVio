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
  rcases hE with ⟨-, rfl⟩ | ⟨h₀, rfl⟩
  · refine ⟨hg.bad, hg.inv, hg.haz, fun q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact hg.log q hq
    · obtain rfl := List.mem_singleton.1 hq
      exact ⟨hx, hsome⟩
  have hle : E ≤ E.cacheQuery (.inr (.inl (x, c))) a := QueryCache.le_cacheQuery _ h₀
  have hcnt : ∀ j, Sha2Role.Counted vp j →
      (E.cacheQuery (.inr (.inl (x, c))) a) (.inl j) = E (.inl j) := fun j _ =>
    QueryCache.cacheQuery_of_ne _ _ (by simp)
  have htl : E (.inr (.inr (.inl (x, c)))) = none := by
    by_contra h
    have := hg.inv.tlBl (x, c) (Option.ne_none_iff_isSome.1 h)
    simp [h₀] at this
  refine ⟨fun hb => hg.bad ?_, hg.inv.of_le hle hcnt fun i => QueryCache.cacheQuery_of_ne _ _
    (by simp), fun h => hg.haz ((sha2Hazard_congr hcnt).1 h), fun q hq => ?_⟩
  · obtain ⟨j, v, v', hv, hv', hne⟩ := hb
    exact ⟨j, v, v', (sha2Src_bl_add_of_tl_none a htl j v).1 hv,
      (sha2Src_bl_add_of_tl_none a htl j v').1 hv', hne⟩
  · rcases List.mem_append.1 hq with hq | hq
    · exact (hg.log q hq).mono hle
    · obtain rfl := List.mem_singleton.1 hq
      exact ⟨hx, hsome⟩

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

end Small

end SLHDSA.Security
