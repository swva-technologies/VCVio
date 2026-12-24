/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Potential

/-!
# The good states of the deferred SHA-2 world

A state of the deferred world is *good* (`Sha2Good ρ`) when no two sources disagree, it keeps
`Sha2DefInv`, no hazard holds, and every logged digest or block query is at the public root `ρ`,
a block query with its part drawn. This module defines good states, the queries the deferred world
is charged at (`Sha2Allowed ρ`), and the facts that carry goodness across a step that changes
little.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}

variable (vp) in
/-- A logged signer query at the public root `ρ`: a digest or block query of an input at `ρ`, a
block query with its part drawn. -/
@[expose] def Sha2LogOk (ρ : Bytes vp.params.n) (E : (sha2ExtSpec vp).QueryCache) :
    Sha2SigQuery vp → Prop
  | .dig x => x.2.2.1 = ρ
  | .blk x c _ => x.2.2.1 = ρ ∧ (E (.inr (.inl (x, c)))).isSome
  | _ => True

variable (vp) in
/-- **A good state of the deferred world.** -/
structure Sha2Good (ρ : Bytes vp.params.n) (p : Sha2DState vp) : Prop where
  /-- No two sources disagree. -/
  bad : ¬sha2Bad p.1
  /-- What the deferred world keeps. -/
  inv : Sha2DefInv p.1
  /-- No hazard holds. -/
  haz : ¬Sha2Hazard vp ρ p.1.2
  /-- Every logged query is at the public root. -/
  log : ∀ q ∈ p.2, Sha2LogOk vp ρ p.1.2 q

variable (vp) in
/-- The queries the deferred world is charged at: digest and block queries at the public root
`ρ`, and every other query. -/
@[expose] def Sha2Allowed (ρ : Bytes vp.params.n) : (sha2SubSpec vp).Domain → Prop
  | .inr (.inl (.dig x)) => x.2.2.1 = ρ
  | .inr (.inl (.blk x _ _)) => x.2.2.1 = ρ
  | _ => True

/-- A logged query stays at the root as the cache grows. -/
theorem Sha2LogOk.mono {ρ : Bytes vp.params.n} {E E' : (sha2ExtSpec vp).QueryCache}
    (hle : E ≤ E') {q : Sha2SigQuery vp} (h : Sha2LogOk vp ρ E q) : Sha2LogOk vp ρ E' q := by
  cases q with
  | blk x c hc =>
      refine ⟨h.1, ?_⟩
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h.2
      rw [hle ha]
      rfl
  | _ => exact h

/-! ## Caches that agree on the counted roles -/

/-- **The hazards read only the counted roles.** -/
theorem sha2Hazard_congr {ρ : Bytes vp.params.n} {E E' : (sha2ExtSpec vp).QueryCache}
    (h : ∀ j, Sha2Role.Counted vp j → E' (.inl j) = E (.inl j)) :
    Sha2Hazard vp ρ E' ↔ Sha2Hazard vp ρ E := by
  have hh : ∀ r s rest, E' (.inl (.hmsg r s rest)) = E (.inl (.hmsg r s rest)) :=
    fun r s rest => h _ trivial
  have hi : ∀ k o msg, E' (.inl (.inner k o msg)) = E (.inl (.inner k o msg)) :=
    fun k o msg => h _ trivial
  have ho : ∀ k e, E' (.inl (.outer k e)) = E (.inl (.outer k e)) := fun k e => h _ trivial
  simp only [Sha2Hazard, Sha2DigColl, Sha2BlkHit, Sha2InnerColl, Sha2OuterHit, Sha2RootHit,
    sha2DigRole, sha2BlkRole, hh, hi, ho]

/-- More cached answers keep a block source. -/
theorem sha2BlkSrc_mono {E E' : (sha2ExtSpec vp).QueryCache} (hle : E ≤ E') {j : Sha2Role vp}
    {v : (sha2RoleSpec vp).Range j} (h : Sha2BlkSrc E j v) : Sha2BlkSrc E' j v := by
  cases j with
  | hmsg r s rest =>
      obtain ⟨x, c, d, a, b, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := h
      exact ⟨x, c, d, a, b, e₁, e₂, e₃, e₄, hle e₅, hle e₆, hle e₇, e₈⟩
  | _ => exact h.elim

/-- More cached answers keep a `PRF_msg` source. -/
theorem sha2OutSrc_mono {E E' : (sha2ExtSpec vp).QueryCache} (hle : E ≤ E') {j : Sha2Role vp}
    {v : (sha2RoleSpec vp).Range j} (h : Sha2OutSrc E j v) : Sha2OutSrc E' j v := by
  cases j with
  | outer k e =>
      obtain ⟨o, msg, e₁, e₂⟩ := h
      exact ⟨o, msg, hle e₁, hle e₂⟩
  | _ => exact h.elim

/-- What the deferred world keeps survives more answers that leave the `hmsg` and inner roles and
the rests of blocks alone. -/
theorem Sha2DefInv.of_le' {st : Sha2SimState vp} {E E' : (sha2ExtSpec vp).QueryCache}
    (hinv : Sha2DefInv (st, E)) (hle : E ≤ E')
    (hh : ∀ r s rest, E' (.inl (.hmsg r s rest)) = E (.inl (.hmsg r s rest)))
    (hi : ∀ k o msg, E' (.inl (.inner k o msg)) = E (.inl (.inner k o msg)))
    (htl : ∀ i, E' (.inr (.inr (.inl i))) = E (.inr (.inr (.inl i)))) :
    Sha2DefInv (st, E') where
  revH r s d x h := by
    obtain ⟨h₁, h₂, h₃⟩ := hinv.revH r s d x h
    exact ⟨h₁, h₂, hle h₃⟩
  revI k e o msg h := hle (hinv.revI k e o msg h)
  tlBl i h := by
    rw [htl] at h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hinv.tlBl i h)
    change (E' (.inr (.inl i))).isSome
    rw [hle ha]
    rfl
  tlMemo i h := by
    rw [htl] at h
    obtain ⟨d, hc, hd, hm⟩ := hinv.tlMemo i h
    exact ⟨d, hc, hle hd, hm⟩
  memoSrc j v h := by
    rcases hinv.memoSrc j v h with h | h | h
    · exact Or.inl (hle h)
    · exact Or.inr (Or.inl (sha2BlkSrc_mono hle h))
    · exact Or.inr (Or.inr (sha2OutSrc_mono hle h))
  memoInner := hinv.memoInner
  digRevH r s rest v h hn := by
    rw [hh] at h
    exact hinv.digRevH r s rest v h hn
  innerRevI k o msg e h := by
    rw [hi] at h
    exact hinv.innerRevI k o msg e h

/-- What the deferred world keeps survives more answers that leave the counted roles and the rests
of blocks alone. -/
theorem Sha2DefInv.of_le {st : Sha2SimState vp} {E E' : (sha2ExtSpec vp).QueryCache}
    (hinv : Sha2DefInv (st, E)) (hle : E ≤ E')
    (hcnt : ∀ j, Sha2Role.Counted vp j → E' (.inl j) = E (.inl j))
    (htl : ∀ i, E' (.inr (.inr (.inl i))) = E (.inr (.inr (.inl i)))) :
    Sha2DefInv (st, E') :=
  hinv.of_le' hle (fun r s rest => hcnt (.hmsg r s rest) trivial)
    (fun k o msg => hcnt (.inner k o msg) trivial) htl

/-- What the deferred world keeps survives a new memo entry with a source in the oracles, away
from the inner strings. -/
theorem Sha2DefInv.memo_add {st : Sha2SimState vp} {E : (sha2ExtSpec vp).QueryCache}
    (hinv : Sha2DefInv (st, E)) {j₀ : Sha2Role vp} {u : (sha2RoleSpec vp).Range j₀}
    (hm : st.memo j₀ = none)
    (hsrc : E (.inl j₀) = some u ∨ Sha2BlkSrc E j₀ u ∨ Sha2OutSrc E j₀ u)
    (hj : ∀ k o msg, j₀ ≠ .inner k o msg) :
    Sha2DefInv ({ st with memo := st.memo.cacheQuery j₀ u }, E) where
  revH := hinv.revH
  revI := hinv.revI
  tlBl := hinv.tlBl
  tlMemo i h := by
    obtain ⟨d, hc, hd, hm'⟩ := hinv.tlMemo i h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hm'
    refine ⟨d, hc, hd, ?_⟩
    change (st.memo.cacheQuery j₀ u (sha2BlkRole vp i.1 d i.2)).isSome
    rw [cacheQuery_apply_of_some_of_none hm u hv]
    rfl
  memoSrc j v h := by
    change st.memo.cacheQuery j₀ u j = some v at h
    rcases (cacheQuery_eq_some_iff_of_none hm u j v).1 h with h | h
    · exact hinv.memoSrc j v h
    · cases h
      exact hsrc
  memoInner k o msg := by
    change st.memo.cacheQuery j₀ u _ = none
    rw [QueryCache.cacheQuery_of_ne _ _ (hj k o msg).symm]
    exact hinv.memoInner k o msg
  digRevH := hinv.digRevH
  innerRevI := hinv.innerRevI

end SLHDSA.Security
