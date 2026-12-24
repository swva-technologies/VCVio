/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import HashSig.SLHDSA.Security.Sha2Charged

/-!
# Good states of the deferred extra queries

After the deferred world's run, the extra queries of its log are made against the final cache
(`sha2Extras`). They draw `H_msg` digests at the digest strings of the logged inputs, the rests of
the logged MGF1 blocks, and inner HMAC digests, and update nothing of the simulator. A state of
this phase is good (`Sha2ExtraGood`) when no two sources disagree, the memo holds values of other
sources and no inner value, every drawn rest has its digest, no hazard holds, and the logged
queries are those of the public root. Every good state of the deferred world is one
(`Sha2Good.extraGood`).

A fresh digest keeps a good state good off the hazards (`sha2ExtraGood_dig_fresh`,
`sha2ExtraGood_inner_fresh`), and a rest drawn after its digest and its part always does
(`sha2ExtraGood_tl`). These need the digest to be at least `n` bytes long and the MGF1 counters
of `H_msg` to be distinct (`Sha2Shape`), as they are at every parameter set of FIPS 205.

## Main definitions

* `Sha2Shape`: `n` is at most the digest length and the MGF1 counters of `H_msg` are distinct.
* `Sha2ExtraGood`: a good state of the extra queries.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}

variable (vp) in
/-- **The shape the bound needs**: `n` is at most the digest length of the wide function, and the
MGF1 blocks of `H_msg` take four-byte counters below `2^32`. -/
structure Sha2Shape : Prop where
  /-- `n` is at most the digest length. -/
  n_le : vp.params.n ≤ sha2Dl vp
  /-- The MGF1 blocks have distinct four-byte counters. -/
  blocks_le : sha2MgfBlocks vp ≤ 2 ^ 32

/-- The four-byte MGF1 counter is injective below `2^32`. -/
theorem mgfCounter_injOn {c c' : ℕ} (hc : c < 2 ^ 32) (hc' : c' < 2 ^ 32)
    (h : mgfCounter c = mgfCounter c') : c = c' := by
  simp only [mgfCounter, VCVio.Algorithms.Sha2.u32be, List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have e := congrArg UInt8.toNat h1
  have f := congrArg UInt8.toNat h2
  have g := congrArg UInt8.toNat h3
  have k := congrArg UInt8.toNat h4
  simp [UInt32.toNat_shiftRight, Nat.toUInt32, UInt32.toNat_ofNat] at e f g k
  omega

/-- Two MGF1 strings of `H_msg` that agree have the same digest and counter. -/
theorem eq_of_mgf_append_eq (hS : Sha2Shape vp) {d d' : Bytes (sha2Dl vp)} {c c' : ℕ}
    (hc : c < sha2MgfBlocks vp) (hc' : c' < sha2MgfBlocks vp)
    (h : d.toList ++ mgfCounter c = d'.toList ++ mgfCounter c') : d = d' ∧ c = c' := by
  obtain ⟨hd, hm⟩ := List.append_inj h (by simp)
  exact ⟨Vector.toList_inj.1 hd,
    mgfCounter_injOn (by have := hS.blocks_le; omega) (by have := hS.blocks_le; omega) hm⟩

variable {ρ : Bytes vp.params.n} {st : Sha2SimState vp} {E : (sha2ExtSpec vp).QueryCache}

/-- An MGF1 string of a drawn digest that begins with the root `ρ` makes the digest begin with
`ρ`. -/
theorem sha2RootHit_of_mgf (hS : Sha2Shape vp) {rest : List Byte}
    (hρ : rest.take vp.params.n = ρ.toList) {x' : Sha2HmsgIn vp} {d : Bytes (sha2Dl vp)} {c : ℕ}
    (hd : E (.inl (sha2DigRole vp x')) = some d) (h : rest = d.toList ++ mgfCounter c) :
    Sha2RootHit vp ρ E := by
  refine ⟨x'.1, x'.2.1, _, d, le_length_of_sha2DigRole rfl, hd, ?_⟩
  rw [← hρ, h, List.take_append_of_le_length (by simpa using hS.n_le)]

variable (vp) in
/-- **A good state of the extra queries**: no two sources disagree, the memo holds values of other
sources and no inner value, every drawn rest has its digest, no hazard holds, and the queries of
the log `l₀` are those of the root `ρ`. -/
structure Sha2ExtraGood (ρ : Bytes vp.params.n) (l₀ : List (Sha2SigQuery vp))
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) : Prop where
  /-- No two sources disagree. -/
  bad : ¬sha2Bad p
  /-- The memo holds values of other sources. -/
  memoSrc : ∀ j v, p.1.memo j = some v →
    p.2 (.inl j) = some v ∨ Sha2BlkSrc p.2 j v ∨ Sha2OutSrc p.2 j v
  /-- The memo holds no inner value. -/
  memoInner : ∀ k o msg, p.1.memo (.inner k o msg) = none
  /-- Every drawn rest has its digest. -/
  tlDig : ∀ i, (p.2 (.inr (.inr (.inl i)))).isSome → (p.2 (.inl (sha2DigRole vp i.1))).isSome
  /-- No hazard holds. -/
  haz : ¬Sha2Hazard vp ρ p.2
  /-- The logged queries are those of the root. -/
  log : ∀ q ∈ l₀, Sha2LogOk vp ρ p.2 q

/-- A good state of the deferred world is a good state of its extra queries. -/
theorem Sha2Good.extraGood {l : List (Sha2SigQuery vp)} (hg : Sha2Good vp ρ ((st, E), l)) :
    Sha2ExtraGood vp ρ l (st, E) :=
  ⟨hg.bad, hg.inv.memoSrc, hg.inv.memoInner, hg.inv.tlDig, hg.haz, hg.log⟩

variable {l₀ : List (Sha2SigQuery vp)}

/-- The memo's sources stay sources in a larger cache. -/
theorem Sha2ExtraGood.memoSrc_mono (hg : Sha2ExtraGood vp ρ l₀ (st, E))
    {E' : (sha2ExtSpec vp).QueryCache} (hle : E ≤ E') (j : Sha2Role vp)
    (v : (sha2RoleSpec vp).Range j) (h : st.memo j = some v) :
    E' (.inl j) = some v ∨ Sha2BlkSrc E' j v ∨ Sha2OutSrc E' j v :=
  (hg.memoSrc j v h).imp (fun h => hle h) (Or.imp (sha2BlkSrc_mono hle) (sha2OutSrc_mono hle))

/-- **A fresh digest at a digest string under the root** keeps a good state good off the
hazards: it meets no other digest under its seed, lands on no MGF1 string holding an answer, is
not the MGF1 string of its own string, and does not begin with the root. -/
theorem sha2ExtraGood_dig_fresh (hS : Sha2Shape vp) (hg : Sha2ExtraGood vp ρ l₀ (st, E))
    {r s : Bytes vp.params.n} {rest : List Byte} (hρ : rest.take vp.params.n = ρ.toList)
    (h₀ : E (.inl (.hmsg r s rest)) = none) (u : (sha2RoleSpec vp).Range (.hmsg r s rest))
    (hfire : ¬((∃ rest', vp.params.n ≤ rest'.length ∧ E (.inl (.hmsg r s rest')) = some u) ∨
      (∃ c < sha2MgfBlocks vp, (E (.inl (.hmsg r s (u.toList ++ mgfCounter c)))).isSome) ∨
      (∃ c < sha2MgfBlocks vp, rest = u.toList ++ mgfCounter c) ∨
      u.toList.take vp.params.n = ρ.toList)) :
    Sha2ExtraGood vp ρ l₀ (st, E.cacheQuery (.inl (.hmsg r s rest)) u) := by
  have hle : E ≤ E.cacheQuery (.inl (.hmsg r s rest)) u := QueryCache.le_cacheQuery _ h₀
  have hroot : ∀ (x' : Sha2HmsgIn vp) d c, E (.inl (sha2DigRole vp x')) = some d →
      rest ≠ d.toList ++ mgfCounter c := fun x' d c hd h =>
    hg.haz (Or.inr (Or.inr (Or.inr (Or.inr (sha2RootHit_of_mgf hS hρ hd h)))))
  have hblk : ∀ v, ¬Sha2BlkSrc E (.hmsg r s rest) v :=
    fun v ⟨x', c, d, _, _, _, _, _, hrest, hd, _⟩ => hroot x' d c hd hrest
  have hnone : ∀ v, ¬Sha2Src (st, E) (.hmsg r s rest) v := by
    rintro v (hv | hv | hv | hv)
    · rw [h₀] at hv
      cases hv
    · rcases hg.memoSrc _ v hv with h | h | h
      · rw [h₀] at h
        cases h
      · exact hblk v h
      · exact h.elim
    · exact hblk v hv
    · exact hv.elim
  refine ⟨not_sha2Bad_of_src_add (sha2Src_role_add_of u rfl h₀ hg.tlDig
      (fun _ _ _ h => by cases h)) hg.bad hnone, hg.memoSrc_mono hle, hg.memoInner,
    fun i h => ?_, fun h => ?_, fun q hq => (hg.log q hq).mono hle⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hg.tlDig i h)
    rw [hle hd]
    rfl
  · rcases sha2Hazard_cacheQuery_hmsg h₀ u h with h | ⟨-, h⟩ | ⟨x', d, c, -, hd, hj⟩
    · exact hg.haz h
    · exact hfire h
    · simp only [sha2BlkRole, Sha2Role.hmsg.injEq] at hj
      exact hroot x' d c hd hj.2.2.symm

/-- **A fresh inner digest** that meets no other inner digest under its key and no outer string
holding an answer keeps a good state good. -/
theorem sha2ExtraGood_inner_fresh (hg : Sha2ExtraGood vp ρ l₀ (st, E)) {k o : Bytes vp.params.n}
    {msg : List Byte} (h₀ : E (.inl (.inner k o msg)) = none)
    (u : (sha2RoleSpec vp).Range (.inner k o msg))
    (hcoll : ∀ o' msg', E (.inl (.inner k o' msg')) ≠ some u)
    (hout : E (.inl (.outer k u)) = none) :
    Sha2ExtraGood vp ρ l₀ (st, E.cacheQuery (.inl (.inner k o msg)) u) := by
  have hle : E ≤ E.cacheQuery (.inl (.inner k o msg)) u := QueryCache.le_cacheQuery _ h₀
  have hnoInner : ∀ v, ¬Sha2Src (st, E) (.inner k o msg) v := by
    rintro v (hv | hv | hv | hv)
    · rw [h₀] at hv
      cases hv
    · rw [hg.memoInner] at hv
      cases hv
    · exact hv.elim
    · exact hv.elim
  have hnoOuter : ∀ v, ¬Sha2Src (st, E) (.outer k u) v := by
    have hos : ∀ v, ¬Sha2OutSrc E (.outer k u) v := fun v ⟨o', msg', he, _⟩ => hcoll o' msg' he
    rintro v (hv | hv | hv | hv)
    · rw [hout] at hv
      cases hv
    · rcases hg.memoSrc (.outer k u) v hv with h | h | h
      · rw [hout] at h
        cases h
      · exact h.elim
      · exact hos v h
    · exact hv.elim
    · exact hos v hv
  have hbad : ¬sha2Bad (st, E.cacheQuery (.inl (.inner k o msg)) u) := by
    cases hpr : E (.inr (.inr (.inr ⟨k, o, msg⟩))) with
    | none =>
        exact not_sha2Bad_of_src_add (sha2Src_role_add_of u rfl h₀ hg.tlDig
          (fun k' o' msg' h => by cases h; exact hpr)) hg.bad hnoInner
    | some w =>
        refine not_sha2Bad_of_src_sub (fun j v =>
          (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨.inner k o msg, u⟩ ∨
            (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨.outer k u, w⟩)
          (fun j v h => ?_) hg.bad (fun j v v' h hv' => ?_) (fun j v v' h h' => ?_)
        · rcases (sha2Src_inner_add_of_pr u rfl h₀ hg.tlDig hpr j v).1 h with h | h
          · exact Or.inl h
          · exact Or.inr h
        · rcases h with h | h <;> cases h
          · exact absurd hv' (hnoInner v')
          · exact absurd hv' (hnoOuter v')
        · rcases h with h | h <;> rcases h' with h' | h' <;> cases h <;> cases h' <;> rfl
  refine ⟨hbad, hg.memoSrc_mono hle, hg.memoInner, fun i h => ?_, fun h => ?_,
    fun q hq => (hg.log q hq).mono hle⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hg.tlDig i h)
    rw [hle hd]
    rfl
  · rcases sha2Hazard_cacheQuery_inner h₀ u h with h | ⟨o', msg', h⟩ | h
    · exact hg.haz h
    · exact hcoll o' msg' h
    · rw [hout] at h
      cases h

/-- **A rest drawn after its digest and its part** keeps a good state good. -/
theorem sha2ExtraGood_tl (hS : Sha2Shape vp) (hg : Sha2ExtraGood vp ρ l₀ (st, E))
    {x : Sha2HmsgIn vp} {c : ℕ} (hc : c < sha2MgfBlocks vp) {a : Bytes (sha2SliceLen vp c)}
    {d : Bytes (sha2Dl vp)} (hbl : E (.inr (.inl (x, c))) = some a)
    (hd : E (.inl (sha2DigRole vp x)) = some d) (htl : E (.inr (.inr (.inl (x, c)))) = none)
    (b : Bytes (sha2Dl vp - sha2SliceLen vp c)) :
    Sha2ExtraGood vp ρ l₀ (st, E.cacheQuery (.inr (.inr (.inl (x, c)))) b) := by
  have hle : E ≤ E.cacheQuery (.inr (.inr (.inl (x, c)))) b := QueryCache.le_cacheQuery _ htl
  have hhit : ∀ v, E (.inl (sha2BlkRole vp x d c)) ≠ some v := fun v h =>
    hg.haz (Or.inr (Or.inl ⟨x, d, c, hc, hd, by rw [h]; rfl⟩))
  have hblk : ∀ v, ¬Sha2BlkSrc E (sha2BlkRole vp x d c) v := by
    rintro v ⟨x', c', d', a', b', h1, h2, hc', hrest, hd', -, htl', -⟩
    obtain ⟨rfl, rfl⟩ := eq_of_mgf_append_eq hS hc hc' hrest
    by_cases hx : x' = x
    · subst hx
      rw [htl] at htl'
      cases htl'
    · have hd'' : E (.inl (.hmsg x.1 x.2.1 (x'.2.2.1.toList ++ x'.2.2.2))) = some d := by
        rw [← h1, ← h2]
        exact hd'
      refine hg.haz (Or.inl ⟨x.1, x.2.1, _, _, d, fun h => hx ?_, le_length_of_sha2DigRole rfl,
        by simp, hd, hd''⟩)
      exact sha2DigRole_injective (vp := vp) (by simp only [sha2DigRole, h1, h2, h])
  have hnone : ∀ v, ¬Sha2Src (st, E) (sha2BlkRole vp x d c) v := by
    rintro v (hv | hv | hv | hv)
    · exact hhit v hv
    · rcases hg.memoSrc _ v hv with h | h | h
      · exact hhit v h
      · exact hblk v h
      · exact h.elim
    · exact hblk v hv
    · exact hv.elim
  refine ⟨not_sha2Bad_of_src_add (sha2Src_tl_add hc b htl hbl hd) hg.bad hnone,
    hg.memoSrc_mono hle, hg.memoInner, fun i h => ?_, fun h => ?_,
    fun q hq => (hg.log q hq).mono hle⟩
  · by_cases hi : i = (x, c)
    · subst hi
      rw [hle hd]
      rfl
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hi)] at h
      obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 (hg.tlDig i h)
      rw [hle hd']
      rfl
  · exact hg.haz ((sha2Hazard_congr fun j _ => QueryCache.cacheQuery_of_ne _ _ (by simp)).1 h)

end SLHDSA.Security
