/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Defer
public import HashSig.SLHDSA.Security.Sha2Charge
public import HashSig.SLHDSA.Security.Sha2Dominated

/-!
# The hazards of the deferred SHA-2 world

In the deferred world (`sha2DeferImpl`), two sources of a role can come to disagree
(`sha2Bad`) only after a fresh digest lands where it should not. This module names those events
(the *hazards*) and the facts the deferred world keeps (`Sha2DefInv`):

* `Sha2DigColl`: two `hmsg` strings under one `(R, PK.seed)` have the same digest;
* `Sha2BlkHit`: an MGF1 string at a digest of an input of `H_msg` holds an answer of the role
  oracle;
* `Sha2InnerColl`: two inner HMAC strings under one key have the same digest;
* `Sha2OuterHit`: an outer HMAC string at an inner digest holds an answer of the role oracle;
* `Sha2RootHit`: a digest at an `hmsg` string begins with the public root.

It then shows how the sources of a state change when the deferred world draws a new answer.

## Main definitions

* `Sha2Hazard`: some hazard holds.
* `Sha2DefInv`: what the deferred world keeps.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}

/-! ## The hazards -/

variable (vp) in
/-- Two `hmsg` strings under one `(R, PK.seed)`, each at least `n` bytes after the seed, have the
same answer of the role oracle. -/
@[expose] def Sha2DigColl (E : (sha2ExtSpec vp).QueryCache) : Prop :=
  ∃ (r s : Bytes vp.params.n) (rest rest' : List Byte) (d : Bytes (sha2Dl vp)), rest ≠ rest' ∧
    vp.params.n ≤ rest.length ∧ vp.params.n ≤ rest'.length ∧
    E (.inl (.hmsg r s rest)) = some d ∧ E (.inl (.hmsg r s rest')) = some d

variable (vp) in
/-- An MGF1 string at the digest of an input of `H_msg` holds an answer of the role oracle. -/
@[expose] def Sha2BlkHit (E : (sha2ExtSpec vp).QueryCache) : Prop :=
  ∃ (x : Sha2HmsgIn vp) (d : Bytes (sha2Dl vp)) (c : ℕ), c < sha2MgfBlocks vp ∧
    E (.inl (sha2DigRole vp x)) = some d ∧ (E (.inl (sha2BlkRole vp x d c))).isSome

variable (vp) in
/-- Two inner HMAC strings under one key have the same answer of the role oracle. -/
@[expose] def Sha2InnerColl (E : (sha2ExtSpec vp).QueryCache) : Prop :=
  ∃ (k o o' : Bytes vp.params.n) (msg msg' : List Byte) (e : Bytes (sha2Dl vp)),
    (o, msg) ≠ (o', msg') ∧ E (.inl (.inner k o msg)) = some e ∧
      E (.inl (.inner k o' msg')) = some e

variable (vp) in
/-- An outer HMAC string at an inner digest under its key holds an answer of the role oracle. -/
@[expose] def Sha2OuterHit (E : (sha2ExtSpec vp).QueryCache) : Prop :=
  ∃ (k o : Bytes vp.params.n) (msg : List Byte) (e : Bytes (sha2Dl vp)),
    E (.inl (.inner k o msg)) = some e ∧ (E (.inl (.outer k e))).isSome

variable (vp) in
/-- An `hmsg` string at least `n` bytes after the seed holds an answer of the role oracle that
begins with the public root `ρ`. -/
@[expose] def Sha2RootHit (ρ : Bytes vp.params.n) (E : (sha2ExtSpec vp).QueryCache) : Prop :=
  ∃ (r s : Bytes vp.params.n) (rest : List Byte) (d : Bytes (sha2Dl vp)),
    vp.params.n ≤ rest.length ∧ E (.inl (.hmsg r s rest)) = some d ∧
      d.toList.take vp.params.n = ρ.toList

variable (vp) in
/-- **Some hazard holds.** -/
@[expose] def Sha2Hazard (ρ : Bytes vp.params.n) (E : (sha2ExtSpec vp).QueryCache) : Prop :=
  Sha2DigColl vp E ∨ Sha2BlkHit vp E ∨ Sha2InnerColl vp E ∨ Sha2OuterHit vp E ∨
    Sha2RootHit vp ρ E

/-! ## What the deferred world keeps -/

/-- **What the deferred world keeps**: recorded digests are in the role oracle; the rest of an
MGF1 block is drawn with its part, after its digest, and with the answer at its string; the memo
holds a value of another source; the simulator records every `hmsg` digest of at least `n` bytes
and every inner digest. -/
structure Sha2DefInv (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) : Prop where
  revH : ∀ r s d x, p.1.revH (r, s, d) = some x →
    x.1 = r ∧ x.2.1 = s ∧ p.2 (.inl (sha2DigRole vp x)) = some d
  revI : ∀ k e o msg, p.1.revI (k, e) = some (o, msg) → p.2 (.inl (.inner k o msg)) = some e
  tlBl : ∀ i, (p.2 (.inr (.inr (.inl i)))).isSome → (p.2 (.inr (.inl i))).isSome
  tlMemo : ∀ i, (p.2 (.inr (.inr (.inl i)))).isSome → ∃ d, i.2 < sha2MgfBlocks vp ∧
    p.2 (.inl (sha2DigRole vp i.1)) = some d ∧ (p.1.memo (sha2BlkRole vp i.1 d i.2)).isSome
  memoSrc : ∀ j v, p.1.memo j = some v →
    p.2 (.inl j) = some v ∨ Sha2BlkSrc p.2 j v ∨ Sha2OutSrc p.2 j v
  memoInner : ∀ k o msg, p.1.memo (.inner k o msg) = none
  digRevH : ∀ r s rest v, p.2 (.inl (.hmsg r s rest)) = some v → vp.params.n ≤ rest.length →
    (p.1.revH (r, s, v)).isSome
  innerRevI : ∀ k o msg e, p.2 (.inl (.inner k o msg)) = some e → (p.1.revI (k, e)).isSome

/-! ## How the sources change -/

section Sources

variable {st st' : Sha2SimState vp} {E : (sha2ExtSpec vp).QueryCache}

/-- A new part of an MGF1 block whose rest is not drawn adds no source. -/
theorem sha2Src_bl_add_of_tl_none {i : Sha2BlkIdx vp} (a : Bytes (sha2SliceLen vp i.2))
    (htl : E (.inr (.inr (.inl i))) = none) (j : Sha2Role vp) (v : (sha2RoleSpec vp).Range j) :
    Sha2Src (st, E.cacheQuery (.inr (.inl i)) a) j v ↔ Sha2Src (st, E) j v := by
  have hE : ∀ j, (E.cacheQuery (.inr (.inl i)) a) (.inl j) = E (.inl j) :=
    fun j => QueryCache.cacheQuery_of_ne _ _ (by simp)
  have hT : ∀ i', (E.cacheQuery (.inr (.inl i)) a) (.inr (.inr (.inl i'))) =
      E (.inr (.inr (.inl i'))) := fun i' => QueryCache.cacheQuery_of_ne _ _ (by simp)
  have hO : Sha2OutSrc (E.cacheQuery (.inr (.inl i)) a) j v ↔ Sha2OutSrc E j v :=
    sha2OutSrc_congr hE (fun y => QueryCache.cacheQuery_of_ne _ _ (by simp)) j v
  have hB : Sha2BlkSrc (E.cacheQuery (.inr (.inl i)) a) j v ↔ Sha2BlkSrc E j v := by
    cases j with
    | hmsg r s rest =>
        constructor
        · rintro ⟨x, c, d, a', b, h1, h2, hc, hr, hd, ha, hb, hv⟩
          rw [hT] at hb
          have hne : ((x, c) : Sha2BlkIdx vp) ≠ i := fun h => by
            subst h
            rw [htl] at hb
            cases hb
          rw [hE] at hd
          rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hne)] at ha
          exact ⟨x, c, d, a', b, h1, h2, hc, hr, hd, ha, hb, hv⟩
        · rintro ⟨x, c, d, a', b, h1, h2, hc, hr, hd, ha, hb, hv⟩
          have hne : ((x, c) : Sha2BlkIdx vp) ≠ i := fun h => by
            subst h
            rw [htl] at hb
            cases hb
          refine ⟨x, c, d, a', b, h1, h2, hc, hr, by rw [hE]; exact hd, ?_, by rw [hT]; exact hb,
            hv⟩
          rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hne)]
          exact ha
    | _ => exact Iff.rfl
  simp only [sha2Src_iff, hE, hB, hO]

/-- A new `PRF_msg` value of an input whose inner digest is not drawn adds no source. -/
theorem sha2Src_pr_add_of_inner_none {y : Sha2PrfIn vp} (w : Bytes vp.params.n)
    (hin : E (.inl (.inner y.skPrf y.optRand y.msg)) = none) (j : Sha2Role vp)
    (v : (sha2RoleSpec vp).Range j) :
    Sha2Src (st, E.cacheQuery (.inr (.inr (.inr y))) w) j v ↔ Sha2Src (st, E) j v := by
  have hE : ∀ j, (E.cacheQuery (.inr (.inr (.inr y))) w) (.inl j) = E (.inl j) :=
    fun j => QueryCache.cacheQuery_of_ne _ _ (by simp)
  have hB : Sha2BlkSrc (E.cacheQuery (.inr (.inr (.inr y))) w) j v ↔ Sha2BlkSrc E j v :=
    sha2BlkSrc_congr hE (fun i => QueryCache.cacheQuery_of_ne _ _ (by simp))
      (fun i => QueryCache.cacheQuery_of_ne _ _ (by simp)) j v
  have hO : Sha2OutSrc (E.cacheQuery (.inr (.inr (.inr y))) w) j v ↔ Sha2OutSrc E j v := by
    cases j with
    | outer k e =>
        constructor
        · rintro ⟨o, msg, he, hp⟩
          rw [hE] at he
          have hne : (⟨k, o, msg⟩ : Sha2PrfIn vp) ≠ y := fun h => by
            subst h
            rw [hin] at he
            cases he
          rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hne)] at hp
          exact ⟨o, msg, he, hp⟩
        · rintro ⟨o, msg, he, hp⟩
          have hne : (⟨k, o, msg⟩ : Sha2PrfIn vp) ≠ y := fun h => by
            subst h
            rw [hin] at he
            cases he
          refine ⟨o, msg, by rw [hE]; exact he, ?_⟩
          rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hne)]
          exact hp
    | _ => exact Iff.rfl
  simp only [sha2Src_iff, hE, hB, hO]

/-- **A new rest of an MGF1 block** whose part and digest are drawn adds exactly the block's
MGF1 string. -/
theorem sha2Src_tl_add {x : Sha2HmsgIn vp} {c : ℕ} (hc : c < sha2MgfBlocks vp)
    {d : Bytes (sha2Dl vp)} {a : Bytes (sha2SliceLen vp c)}
    (b : Bytes (sha2Dl vp - sha2SliceLen vp c)) (htl : E (.inr (.inr (.inl (x, c)))) = none)
    (hbl : E (.inr (.inl (x, c))) = some a) (hd : E (.inl (sha2DigRole vp x)) = some d)
    (j : Sha2Role vp) (v : (sha2RoleSpec vp).Range j) :
    Sha2Src (st, E.cacheQuery (.inr (.inr (.inl (x, c)))) b) j v ↔
      Sha2Src (st, E) j v ∨ (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) =
        ⟨sha2BlkRole vp x d c, sha2BlkVal vp a b⟩ := by
  have hE : ∀ j, (E.cacheQuery (.inr (.inr (.inl (x, c)))) b) (.inl j) = E (.inl j) :=
    fun j => QueryCache.cacheQuery_of_ne _ _ (by simp)
  have hL : ∀ i, (E.cacheQuery (.inr (.inr (.inl (x, c)))) b) (.inr (.inl i)) =
      E (.inr (.inl i)) := fun i => QueryCache.cacheQuery_of_ne _ _ (by simp)
  have hO : Sha2OutSrc (E.cacheQuery (.inr (.inr (.inl (x, c)))) b) j v ↔ Sha2OutSrc E j v :=
    sha2OutSrc_congr hE (fun y => QueryCache.cacheQuery_of_ne _ _ (by simp)) j v
  have hB : Sha2BlkSrc (E.cacheQuery (.inr (.inr (.inl (x, c)))) b) j v ↔ Sha2BlkSrc E j v ∨
      (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) =
        ⟨sha2BlkRole vp x d c, sha2BlkVal vp a b⟩ := by
    cases j with
    | hmsg r s rest =>
        constructor
        · rintro ⟨x', c', d', a', b', rfl, rfl, hc', rfl, hd', ha', hb', rfl⟩
          rw [hE] at hd'
          rw [hL] at ha'
          by_cases hi : (x', c') = (x, c)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
            rw [QueryCache.cacheQuery_self] at hb'
            obtain rfl := Option.some.inj hb'
            obtain rfl := Option.some.inj (ha'.symm.trans hbl)
            obtain rfl := Option.some.inj (hd'.symm.trans hd)
            exact Or.inr rfl
          · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hi)] at hb'
            exact Or.inl ⟨x', c', d', a', b', rfl, rfl, hc', rfl, hd', ha', hb', rfl⟩
        · rintro (⟨x', c', d', a', b', hr, hs, hc', hrest, hd', ha', hb', hv⟩ | heq)
          · exact ⟨x', c', d', a', b', hr, hs, hc', hrest, by rw [hE]; exact hd',
              by rw [hL]; exact ha', cacheQuery_apply_of_some_of_none htl b hb', hv⟩
          · have h1 := congrArg Sigma.fst heq
            simp only [sha2BlkRole, Sha2Role.hmsg.injEq] at h1
            obtain ⟨rfl, rfl, rfl⟩ := h1
            have hv := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
            subst hv
            exact ⟨x, c, d, a, b, rfl, rfl, hc, rfl, by rw [hE]; exact hd, by rw [hL]; exact hbl,
              QueryCache.cacheQuery_self _ _ _, rfl⟩
    | _ => exact ⟨fun h => h.elim,
        fun h => h.elim (fun h => h.elim) fun h => by cases congrArg Sigma.fst h⟩
  simp only [sha2Src_iff, hE, hB, hO]
  tauto

/-- **A new role oracle entry** adds exactly itself to the sources when no rest of a block waits
for it as a digest and, at an inner string, no `PRF_msg` value waits for it. -/
theorem sha2Src_role_add_of {j₀ : Sha2Role vp} (u : (sha2RoleSpec vp).Range j₀)
    (hmemo : st'.memo = st.memo) (h₀ : E (.inl j₀) = none)
    (htl : ∀ i, (E (.inr (.inr (.inl i)))).isSome → (E (.inl (sha2DigRole vp i.1))).isSome)
    (hpr : ∀ k o msg, j₀ = .inner k o msg → E (.inr (.inr (.inr ⟨k, o, msg⟩))) = none)
    (j : Sha2Role vp) (v : (sha2RoleSpec vp).Range j) :
    Sha2Src (st', E.cacheQuery (.inl j₀) u) j v ↔
      Sha2Src (st, E) j v ∨ (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨j₀, u⟩ := by
  have hE : (E.cacheQuery (.inl j₀) u) (.inl j) = some v ↔
      E (.inl j) = some v ∨ (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨j₀, u⟩ := by
    rw [cacheQuery_eq_some_iff_of_none h₀]
    simp only [Sigma.mk.injEq, Sum.inl.injEq]
  have hkeep : ∀ {t} {w : (sha2ExtSpec vp).Range t}, E t = some w →
      (E.cacheQuery (.inl j₀) u) t = some w := fun h => cacheQuery_apply_of_some_of_none h₀ u h
  have hB : Sha2BlkSrc (E.cacheQuery (.inl j₀) u) j v ↔ Sha2BlkSrc E j v := by
    cases j with
    | hmsg r s rest =>
        constructor
        · rintro ⟨x, c, d, a, b, h1, h2, hc, hr, hd, ha, hb, hv⟩
          have ha' : E (.inr (.inl (x, c))) = some a :=
            (QueryCache.cacheQuery_of_ne _ _ (by simp)).symm.trans ha
          have hb' : E (.inr (.inr (.inl (x, c)))) = some b :=
            (QueryCache.cacheQuery_of_ne _ _ (by simp)).symm.trans hb
          have hdig : (E (.inl (sha2DigRole vp x))).isSome := htl (x, c) (by simp [hb'])
          obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 hdig
          obtain rfl : d' = d := Option.some.inj ((hkeep hd').symm.trans hd)
          exact ⟨x, c, d', a, b, h1, h2, hc, hr, hd', ha', hb', hv⟩
        · rintro ⟨x, c, d, a, b, h1, h2, hc, hr, hd, ha, hb, hv⟩
          exact ⟨x, c, d, a, b, h1, h2, hc, hr, hkeep hd, hkeep ha, hkeep hb, hv⟩
    | _ => exact Iff.rfl
  have hO : Sha2OutSrc (E.cacheQuery (.inl j₀) u) j v ↔ Sha2OutSrc E j v := by
    cases j with
    | outer k e =>
        constructor
        · rintro ⟨o, msg, he, hp⟩
          have hp' : E (.inr (.inr (.inr ⟨k, o, msg⟩))) = some v := by
            rwa [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hp
          have hne : j₀ ≠ .inner k o msg := fun h => by
            rw [hpr k o msg h] at hp'
            cases hp'
          rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hne.symm)] at he
          exact ⟨o, msg, he, hp'⟩
        · rintro ⟨o, msg, he, hp⟩
          exact ⟨o, msg, hkeep he, hkeep hp⟩
    | _ => exact Iff.rfl
  simp only [sha2Src_iff, hmemo, hE, hB, hO]
  tauto

/-- **A new inner digest whose `PRF_msg` value is drawn** adds itself and the outer string at it,
with that value, to the sources, when no rest of a block waits for it as a digest. -/
theorem sha2Src_inner_add_of_pr {k o : Bytes vp.params.n} {msg : List Byte}
    (u : (sha2RoleSpec vp).Range (.inner k o msg)) {w : Bytes vp.params.n}
    (hmemo : st'.memo = st.memo)
    (h₀ : E (.inl (.inner k o msg)) = none)
    (htl : ∀ i, (E (.inr (.inr (.inl i)))).isSome → (E (.inl (sha2DigRole vp i.1))).isSome)
    (hpr : E (.inr (.inr (.inr ⟨k, o, msg⟩))) = some w) (j : Sha2Role vp)
    (v : (sha2RoleSpec vp).Range j) :
    Sha2Src (st', E.cacheQuery (.inl (.inner k o msg)) u) j v ↔
      Sha2Src (st, E) j v ∨
        (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨.inner k o msg, u⟩ ∨
          (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨.outer k u, w⟩ := by
  have hE : (E.cacheQuery (.inl (.inner k o msg)) u) (.inl j) = some v ↔
      E (.inl j) = some v ∨
        (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨.inner k o msg, u⟩ := by
    rw [cacheQuery_eq_some_iff_of_none h₀]
    simp only [Sigma.mk.injEq, Sum.inl.injEq]
  have hkeep : ∀ {t} {w : (sha2ExtSpec vp).Range t}, E t = some w →
      (E.cacheQuery (.inl (.inner k o msg)) u) t = some w := fun h =>
    cacheQuery_apply_of_some_of_none h₀ u h
  have hB : Sha2BlkSrc (E.cacheQuery (.inl (.inner k o msg)) u) j v ↔ Sha2BlkSrc E j v := by
    cases j with
    | hmsg r s rest =>
        constructor
        · rintro ⟨x, c, d, a, b, h1, h2, hc, hr, hd, ha, hb, hv⟩
          have ha' : E (.inr (.inl (x, c))) = some a :=
            (QueryCache.cacheQuery_of_ne _ _ (by simp)).symm.trans ha
          have hb' : E (.inr (.inr (.inl (x, c)))) = some b :=
            (QueryCache.cacheQuery_of_ne _ _ (by simp)).symm.trans hb
          have hdig : (E (.inl (sha2DigRole vp x))).isSome := htl (x, c) (by simp [hb'])
          obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 hdig
          obtain rfl : d' = d := Option.some.inj ((hkeep hd').symm.trans hd)
          exact ⟨x, c, d', a, b, h1, h2, hc, hr, hd', ha', hb', hv⟩
        · rintro ⟨x, c, d, a, b, h1, h2, hc, hr, hd, ha, hb, hv⟩
          exact ⟨x, c, d, a, b, h1, h2, hc, hr, hkeep hd, hkeep ha, hkeep hb, hv⟩
    | _ => exact Iff.rfl
  have hO : Sha2OutSrc (E.cacheQuery (.inl (.inner k o msg)) u) j v ↔ Sha2OutSrc E j v ∨
      (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨.outer k u, w⟩ := by
    cases j with
    | outer k' e =>
        constructor
        · rintro ⟨o', msg', he, hp⟩
          have hp' : E (.inr (.inr (.inr ⟨k', o', msg'⟩))) = some v :=
            (QueryCache.cacheQuery_of_ne _ _ (by simp)).symm.trans hp
          by_cases hi : (Sha2Role.inner k' o' msg' : Sha2Role vp) = .inner k o msg
          · obtain ⟨rfl, rfl, rfl⟩ := Sha2Role.inner.inj hi
            rw [QueryCache.cacheQuery_self] at he
            obtain rfl := Option.some.inj he
            obtain rfl := Option.some.inj (hp'.symm.trans hpr)
            exact Or.inr rfl
          · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hi)] at he
            exact Or.inl ⟨o', msg', he, hp'⟩
        · rintro (⟨o', msg', he, hp⟩ | heq)
          · exact ⟨o', msg', hkeep he, hkeep hp⟩
          · have h1 := congrArg Sigma.fst heq
            simp only at h1
            obtain ⟨rfl, rfl⟩ := h1
            have hv := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
            subst hv
            exact ⟨o, msg, QueryCache.cacheQuery_self _ _ _, hkeep hpr⟩
    | _ => exact ⟨fun h => h.elim,
        fun h => h.elim (fun h => h.elim) fun h => by cases congrArg Sigma.fst h⟩
  simp only [sha2Src_iff, hmemo, hE, hB, hO]
  tauto

end Sources

end SLHDSA.Security
