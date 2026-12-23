/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Sim
public import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
# The role world is dominated by the simulated world until bad

A state of the simulated world with `extra = true` holds, for a role string, values from several
sources (`Sha2Src`): the role oracle at the string, the simulator's answer there, an MGF1 block
whose digest, part and rest are in the oracles, and the `PRF_msg` value of an input whose inner
HMAC digest the string holds. The view `sha2View` reads a role cache off a state, taking at each
string a value of a source, and the state is bad (`sha2Bad`) when two sources disagree.

Every step of the simulated world, read through the view, is a step of the role world until the
state turns bad (`sha2TImpl_dominatedUntilBad`).

## Main definitions

* `Sha2Src`: the sources of a value of a role string in a state of the simulated world.
* `sha2View`: the role cache a state shows.
* `sha2Bad`: two sources disagree.
* `Sha2Inv`: the invariant of the simulated world.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}

/-! ## The role cache of a predicate -/

section srcCache

variable {ι : Type} {spec : OracleSpec ι}

open Classical in
/-- The cache holding at each point a value satisfying `P`, if there is one. -/
@[expose] noncomputable def srcCache (P : (t : ι) → spec.Range t → Prop) : spec.QueryCache :=
  QueryCache.ofFn fun t => if h : ∃ v, P t v then some h.choose else none

open Classical in
theorem srcCache_apply (P : (t : ι) → spec.Range t → Prop) (t : ι) :
    srcCache P t = if h : ∃ v, P t v then some h.choose else none := rfl

/-- Predicates with the same values at a point give the same entry there. -/
theorem srcCache_apply_congr {P P' : (t : ι) → spec.Range t → Prop} {t : ι}
    (h : ∀ v, P t v ↔ P' t v) : srcCache P t = srcCache P' t := by
  classical
  have : P t = P' t := funext fun v => propext (h v)
  rw [srcCache_apply, srcCache_apply]
  change (fun Q : spec.Range t → Prop => if h : ∃ v, Q v then some h.choose else none) (P t) =
    (fun Q : spec.Range t → Prop => if h : ∃ v, Q v then some h.choose else none) (P' t)
  rw [this]

/-- At a point where the predicate holds of exactly one value, the entry is that value. -/
theorem srcCache_apply_of_unique {P : (t : ι) → spec.Range t → Prop} {t : ι} {u : spec.Range t}
    (hu : P t u) (huniq : ∀ v, P t v → v = u) : srcCache P t = some u := by
  have h : ∃ v, P t v := ⟨u, hu⟩
  rw [srcCache_apply, dite_eq_left_of_eq_true (eq_true h), huniq _ h.choose_spec]

/-- At a point where the predicate holds of no value, there is no entry. -/
theorem srcCache_apply_of_forall_not {P : (t : ι) → spec.Range t → Prop} {t : ι}
    (h : ∀ v, ¬P t v) : srcCache P t = none := by
  rw [srcCache_apply, dite_eq_right_of_eq_false (eq_false fun ⟨v, hv⟩ => h v hv)]

/-- An entry of the cache satisfies the predicate. -/
theorem srcCache_apply_eq_some {P : (t : ι) → spec.Range t → Prop} {t : ι} {u : spec.Range t}
    (h : srcCache P t = some u) : P t u := by
  rw [srcCache_apply] at h
  split_ifs at h with hex
  · cases h
    exact hex.choose_spec

end srcCache

/-! ## Sources and the view -/

/-- An MGF1 block as a source at an `hmsg` string: the string is `d ‖ ctr_c` under `(R, PK.seed)`
of an input whose digest string holds `d` in the role oracle, and whose part and rest of block
`c` are in the oracles. -/
@[expose] def Sha2BlkSrc (E : (sha2ExtSpec vp).QueryCache) :
    (j : Sha2Role vp) → (sha2RoleSpec vp).Range j → Prop
  | .hmsg r s rest, v => ∃ (x : Sha2HmsgIn vp) (c : ℕ) (d : Bytes (sha2Dl vp))
      (a : Bytes (sha2SliceLen vp c)) (b : Bytes (sha2Dl vp - sha2SliceLen vp c)),
      x.1 = r ∧ x.2.1 = s ∧ c < sha2MgfBlocks vp ∧ rest = d.toList ++ mgfCounter c ∧
      E (.inl (sha2DigRole vp x)) = some d ∧ E (.inr (.inl (x, c))) = some a ∧
      E (.inr (.inr (.inl (x, c)))) = some b ∧ v = sha2BlkVal vp a b
  | _, _ => False

/-- `PRF_msg` as a source at an `outer` string: the key and the inner digest of an input whose
inner string holds that digest in the role oracle, and whose `PRF_msg` value is in the oracle. -/
@[expose] def Sha2OutSrc (E : (sha2ExtSpec vp).QueryCache) :
    (j : Sha2Role vp) → (sha2RoleSpec vp).Range j → Prop
  | .outer k e, v => ∃ (o : Bytes vp.params.n) (msg : List Byte),
      E (.inl (.inner k o msg)) = some e ∧ E (.inr (.inr (.inr ⟨k, o, msg⟩))) = some v
  | _, _ => False

/-- **The sources of a value at a role string**: the role oracle, the simulator's answer, an MGF1
block and `PRF_msg`. -/
@[expose] def Sha2Src (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) (j : Sha2Role vp)
    (v : (sha2RoleSpec vp).Range j) : Prop :=
  p.2 (.inl j) = some v ∨ p.1.memo j = some v ∨ Sha2BlkSrc p.2 j v ∨ Sha2OutSrc p.2 j v

/-- **The role cache a state shows.** -/
@[expose] noncomputable def sha2View (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2RoleSpec vp).QueryCache :=
  srcCache (Sha2Src p)

/-- **Two sources disagree.** -/
@[expose] def sha2Bad (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) : Prop :=
  ∃ (j : Sha2Role vp) (v v' : (sha2RoleSpec vp).Range j), Sha2Src p j v ∧ Sha2Src p j v' ∧ v ≠ v'

/-- **The invariant of the simulated world**: a recorded digest of `H_msg` or inner HMAC digest is
in the role oracle at its string under the recorded input, the part and the rest of a block are
drawn together and after the digest, and `PRF_msg` after the inner digest. -/
structure Sha2Inv (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) : Prop where
  revH : ∀ r s d x, p.1.revH (r, s, d) = some x →
    x.1 = r ∧ x.2.1 = s ∧ p.2 (.inl (sha2DigRole vp x)) = some d
  revI : ∀ k e o msg, p.1.revI (k, e) = some (o, msg) → p.2 (.inl (.inner k o msg)) = some e
  blTl : ∀ i, (p.2 (.inr (.inl i))).isSome = (p.2 (.inr (.inr (.inl i)))).isSome
  blDig : ∀ i, (p.2 (.inr (.inl i))).isSome → (p.2 (.inl (sha2DigRole vp i.1))).isSome
  prInner : ∀ y : Sha2PrfIn vp, (p.2 (.inr (.inr (.inr y)))).isSome →
    (p.2 (.inl (.inner y.skPrf y.optRand y.msg))).isSome

/-- Off a bad state, a source is the view. -/
theorem sha2View_apply_of_src {p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache}
    (hb : ¬sha2Bad p) {j : Sha2Role vp} {v : (sha2RoleSpec vp).Range j} (h : Sha2Src p j v) :
    sha2View p j = some v :=
  srcCache_apply_of_unique h fun v' hv' => by
    by_contra hne
    exact hb ⟨j, v', v, hv', h, hne⟩

/-! ## Updating a cache at a new point -/

section cacheUpdate

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}

/-- The entries of a cache updated at a point it does not hold: the old entries and the new one. -/
theorem cacheQuery_eq_some_iff_of_none {c : spec.QueryCache} {t₀ : ι} (h₀ : c t₀ = none)
    (u : spec.Range t₀) (t : ι) (v : spec.Range t) :
    (c.cacheQuery t₀ u) t = some v ↔
      c t = some v ∨ (⟨t, v⟩ : (t : ι) × spec.Range t) = ⟨t₀, u⟩ := by
  by_cases ht : t = t₀
  · subst ht
    simp only [QueryCache.cacheQuery_self, h₀, reduceCtorEq, false_or, Option.some.injEq,
      Sigma.mk.injEq, heq_eq_eq, true_and]
    exact eq_comm
  · rw [QueryCache.cacheQuery_of_ne _ _ ht]
    simp only [Sigma.mk.injEq, ht, false_and, or_false]

/-- Updating a cache at a point it does not hold keeps its entries. -/
theorem cacheQuery_apply_of_some_of_none {c : spec.QueryCache} {t₀ : ι} (h₀ : c t₀ = none)
    (u : spec.Range t₀) {t : ι} {v : spec.Range t} (h : c t = some v) :
    (c.cacheQuery t₀ u) t = some v :=
  (cacheQuery_eq_some_iff_of_none h₀ u t v).2 (Or.inl h)

end cacheUpdate

/-- The sources of a value at a role string, read off the oracle cache and the simulator's
answers. -/
theorem sha2Src_iff (st : Sha2SimState vp) (E : (sha2ExtSpec vp).QueryCache) (j : Sha2Role vp)
    (v : (sha2RoleSpec vp).Range j) :
    Sha2Src (st, E) j v ↔
      E (.inl j) = some v ∨ st.memo j = some v ∨ Sha2BlkSrc E j v ∨ Sha2OutSrc E j v :=
  Iff.rfl

/-- **A new role oracle entry** adds exactly itself to the sources, under the invariant: no block
or `PRF_msg` value waits for a digest that was not drawn. -/
theorem sha2Src_role_add {st st' : Sha2SimState vp} {E : (sha2ExtSpec vp).QueryCache}
    {j₀ : Sha2Role vp} (u : (sha2RoleSpec vp).Range j₀) (hmemo : st'.memo = st.memo)
    (hinv : Sha2Inv (st, E)) (h₀ : E (.inl j₀) = none) (j : Sha2Role vp)
    (v : (sha2RoleSpec vp).Range j) :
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
          have ha' : E (.inr (.inl (x, c))) = some a := by
            rwa [QueryCache.cacheQuery_of_ne _ _ (by simp)] at ha
          have hdig : (E (.inl (sha2DigRole vp x))).isSome := hinv.blDig (x, c) (by simp [ha'])
          have hd' : E (.inl (sha2DigRole vp x)) = some d := by
            obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 hdig
            have hdd : d' = d := Option.some.inj ((hkeep hd').symm.trans hd)
            rw [← hdd]
            exact hd'
          refine ⟨x, c, d, a, b, h1, h2, hc, hr, hd', ha', ?_, hv⟩
          rwa [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hb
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
          have hin : (E (.inl (.inner k o msg))).isSome :=
            hinv.prInner ⟨k, o, msg⟩ (by rw [hp']; rfl)
          obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 hin
          have hee : e' = e := Option.some.inj ((hkeep he').symm.trans he)
          exact ⟨o, msg, hee ▸ he', hp'⟩
        · rintro ⟨o, msg, he, hp⟩
          exact ⟨o, msg, hkeep he, hkeep hp⟩
    | _ => exact Iff.rfl
  simp only [sha2Src_iff, hmemo, hE, hB, hO]
  tauto

/-! ## The view after new sources -/

section view

variable {p p' : Sha2SimState vp × (sha2ExtSpec vp).QueryCache}

/-- States with the same sources show the same role cache. -/
theorem sha2View_eq_of_src_iff (h : ∀ j v, Sha2Src p' j v ↔ Sha2Src p j v) :
    sha2View p' = sha2View p :=
  QueryCache.ext fun j => srcCache_apply_congr fun v => h j v

/-- One new source: off a bad state, the view gains its entry. -/
theorem sha2View_eq_cacheQuery {j₀ : Sha2Role vp} {u : (sha2RoleSpec vp).Range j₀}
    (h : ∀ j v, Sha2Src p' j v ↔
      Sha2Src p j v ∨ (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨j₀, u⟩)
    (hb : ¬sha2Bad p') : sha2View p' = (sha2View p).cacheQuery j₀ u := by
  refine QueryCache.ext fun j => ?_
  by_cases hj : j = j₀
  · subst hj
    rw [QueryCache.cacheQuery_self]
    exact sha2View_apply_of_src hb ((h _ _).2 (Or.inr rfl))
  · rw [QueryCache.cacheQuery_of_ne _ _ hj]
    refine srcCache_apply_congr fun v => ?_
    rw [h j v]
    simp only [Sigma.mk.injEq, hj, false_and, or_false]

/-- One new source at a string with no source keeps a good state good. -/
theorem not_sha2Bad_of_src_add {j₀ : Sha2Role vp} {u : (sha2RoleSpec vp).Range j₀}
    (h : ∀ j v, Sha2Src p' j v ↔
      Sha2Src p j v ∨ (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨j₀, u⟩)
    (hb : ¬sha2Bad p) (hnone : ∀ v, ¬Sha2Src p j₀ v) : ¬sha2Bad p' := by
  rintro ⟨j, v, v', hv, hv', hne⟩
  rcases (h j v).1 hv with hv | hv <;> rcases (h j v').1 hv' with hv' | hv'
  · exact hb ⟨j, v, v', hv, hv', hne⟩
  · cases hv'
    exact hnone _ hv
  · cases hv
    exact hnone _ hv'
  · cases hv
    cases hv'
    exact hne rfl

/-- One new source at a string with a source: off a bad state, it agrees, and the view is the
same. -/
theorem sha2View_eq_of_src_add_of_src {j₀ : Sha2Role vp} {u w : (sha2RoleSpec vp).Range j₀}
    (h : ∀ j v, Sha2Src p' j v ↔
      Sha2Src p j v ∨ (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨j₀, u⟩)
    (hw : Sha2Src p j₀ w) (hb : ¬sha2Bad p') : u = w ∧ sha2View p' = sha2View p := by
  have hu : Sha2Src p' j₀ u := (h _ _).2 (Or.inr rfl)
  have hw' : Sha2Src p' j₀ w := (h _ _).2 (Or.inl hw)
  have huw : u = w := by
    by_contra hne
    exact hb ⟨j₀, u, w, hu, hw', hne⟩
  subst huw
  refine ⟨rfl, sha2View_eq_of_src_iff fun j v => ⟨fun hv => ?_, fun hv => (h j v).2 (Or.inl hv)⟩⟩
  rcases (h j v).1 hv with hv | hv
  · exact hv
  · cases hv
    exact hw

end view

/-! ## A step that queries one role oracle -/

/-- **A step that queries one role oracle in both worlds** is dominated: the simulated world
queries the role oracle at `j₀` and keeps the simulator's answers, and the role world queries
`j₀`, both with the same answer map. -/
theorem sha2Step_role {t : (sha2SubSpec vp).Domain}
    {p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache}
    (hinv : Sha2Inv p) (hb : ¬sha2Bad p) (j₀ : Sha2Role vp)
    (G : (sha2RoleSpec vp).Range j₀ → (sha2SubSpec vp).Range t)
    (st' : (sha2RoleSpec vp).Range j₀ → Sha2SimState vp) (hst' : ∀ u, (st' u).memo = p.1.memo)
    (hT : (sha2TImpl vp true t).run p = (fun y => (G y.1, (st' y.1, y.2))) <$>
      ((sha2ExtSpec vp).randomOracle (.inl j₀)).run p.2)
    (hW : (sha2W1SubImpl vp t).run (sha2View p) = (fun y => (G y.1, y.2)) <$>
      ((sha2RoleSpec vp).randomOracle j₀).run (sha2View p)) :
    ∃ φ : (sha2SubSpec vp).Range t × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache) →
        (sha2SubSpec vp).Range t × (sha2RoleSpec vp).QueryCache,
      (sha2W1SubImpl vp t).run (sha2View p) =ᵈ φ <$> (sha2TImpl vp true t).run p ∧
        ∀ z ∈ support ((sha2TImpl vp true t).run p), ¬sha2Bad z.2 → φ z = (z.1, sha2View z.2) := by
  obtain ⟨st, E⟩ := p
  rw [hT, hW, randomOracle.run_eq, randomOracle.run_eq]
  cases hE : E (.inl j₀) with
  | some v =>
      have hv : sha2View (st, E) j₀ = some v := sha2View_apply_of_src hb (Or.inl hE)
      have hview : sha2View (st' v, E) = sha2View (st, E) :=
        sha2View_eq_of_src_iff fun j w => by simp only [sha2Src_iff, hst']
      refine ⟨fun z => (z.1, sha2View (st, E)), ?_, ?_⟩
      · simp only [hv, map_pure]
        exact EvalDistEq.rfl
      · intro z hz _
        simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp only [hview]
  | none =>
      have hsrc : ∀ u : (sha2RoleSpec vp).Range j₀, ∀ j w,
          Sha2Src (st' u, E.cacheQuery (.inl j₀) u) j w ↔
          Sha2Src (st, E) j w ∨
            (⟨j, w⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨j₀, u⟩ :=
        fun u => sha2Src_role_add u (hst' u) hinv hE
      cases hw : sha2View (st, E) j₀ with
      | some w =>
          have hsw : Sha2Src (st, E) j₀ w := srcCache_apply_eq_some hw
          refine ⟨fun _ => (G w, sha2View (st, E)), ?_, ?_⟩
          · simp only [map_pure]
            exact (EvalDistEq.map_const _ _).symm
          · intro z hz hbz
            simp only [map_bind, map_pure, support_bind, support_pure, Set.mem_iUnion,
              Set.mem_singleton_iff] at hz
            obtain ⟨u, -, rfl⟩ := hz
            obtain ⟨huw, hview⟩ := sha2View_eq_of_src_add_of_src (hsrc u) hsw hbz
            subst huw
            simp only [hview]
      | none =>
          have hnone : ∀ w, ¬Sha2Src (st, E) j₀ w := fun w hsw => by
            rw [sha2View_apply_of_src hb hsw] at hw
            cases hw
          refine ⟨fun z => (z.1, sha2View z.2), ?_, fun _ _ _ => rfl⟩
          have hview : ∀ u : (sha2RoleSpec vp).Range j₀,
              sha2View (st' u, E.cacheQuery (.inl j₀) u) = (sha2View (st, E)).cacheQuery j₀ u :=
            fun u => sha2View_eq_cacheQuery (hsrc u) (not_sha2Bad_of_src_add (hsrc u) hb hnone)
          simp only [map_bind, map_pure, hview]
          exact EvalDistEq.rfl

/-! ## The runs of single steps -/

/-- A step of the simulated world is its simulator step, with its oracle queries answered by the
lazy oracles. -/
theorem sha2TImpl_run (extra : Bool) (t : (sha2SubSpec vp).Domain)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp extra t).run p = (fun y => (y.1.1, (y.1.2, y.2))) <$>
      (simulateQ (sha2ExtSpec vp).romImpl ((sha2SimImpl vp extra t).run p.1)).run p.2 := rfl

/-- A signer step of the simulated world: the signer's queries, the simulator's state kept. -/
theorem sha2TImpl_run_sig (extra : Bool) (q : Sha2SigQuery vp)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp extra (.inr (.inl q))).run p = (fun y => (y.1, (p.1, y.2))) <$>
      (simulateQ (sha2ExtSpec vp).romImpl
        ((if extra then sha2SigExtra vp q else pure ()) >>= fun _ => sha2SigBase vp q)).run p.2 := by
  rw [sha2TImpl_run]
  change (fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ (sha2ExtSpec vp).romImpl
    ((liftM ((if extra then sha2SigExtra vp q else pure ()) >>= fun _ => sha2SigBase vp q) :
      StateT (Sha2SimState vp) (OracleComp (unifSpec + sha2ExtSpec vp)) _).run p.1)).run p.2 = _
  simp only [liftM, StateT.run_monadLift, monadLift_self]
  generalize ((if extra then sha2SigExtra vp q else pure ()) >>= fun _ => sha2SigBase vp q) = X
  rw [bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map]

/-- A query of a role oracle of the simulated world is the lazy oracle at the role. -/
theorem simulateQ_romImpl_extRole (j : Sha2Role vp) :
    simulateQ (sha2ExtSpec vp).romImpl (extRole vp j) = (sha2ExtSpec vp).randomOracle (.inl j) :=
  simulateQ_romImpl_roQuery _

/-- A query of the roles in the role world is the lazy oracle at the role. -/
theorem simulateQ_romImpl_roleQuery (j : Sha2Role vp) :
    simulateQ (sha2RoleSpec vp).romImpl
        (query (spec := unifSpec + sha2RoleSpec vp) (.inr j) :
          OracleComp (unifSpec + sha2RoleSpec vp) ((sha2RoleSpec vp).Range j)) =
      (sha2RoleSpec vp).randomOracle j :=
  simulateQ_romImpl_roQuery _

/-- A computation followed by `pure ()`, run in a stateful handler. -/
theorem run_simulateQ_bind_pure_unit {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (X : OracleComp spec α) (c : σ) :
    (simulateQ impl (X >>= fun _ => pure ())).run c =
      (fun y => ((), y.2)) <$> (simulateQ impl X).run c := by
  rw [simulateQ_bind, StateT.run_bind]
  simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp]

/-! ## The steps that query one role oracle -/

theorem sha2Step_sig_thash (s k xs) (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache)
    (hinv : Sha2Inv p) (hb : ¬sha2Bad p) :
    ∃ φ : (sha2SubSpec vp).Range (.inr (.inl (.thash s k xs))) ×
        (Sha2SimState vp × (sha2ExtSpec vp).QueryCache) →
        (sha2SubSpec vp).Range (.inr (.inl (.thash s k xs))) × (sha2RoleSpec vp).QueryCache,
      (sha2W1SubImpl vp (.inr (.inl (.thash s k xs)))).run (sha2View p) =ᵈ
          φ <$> (sha2TImpl vp true (.inr (.inl (.thash s k xs)))).run p ∧
        ∀ z ∈ support ((sha2TImpl vp true (.inr (.inl (.thash s k xs)))).run p),
          ¬sha2Bad z.2 → φ z = (z.1, sha2View z.2) := by
  refine sha2Step_role hinv hb (.thash s k xs) id (fun _ => p.1) (fun _ => rfl) ?_ ?_
  · rw [sha2TImpl_run_sig]
    change _ <$> (simulateQ (sha2ExtSpec vp).romImpl (extRole vp (.thash s k xs))).run p.2 = _
    rw [simulateQ_romImpl_extRole]
    rfl
  · change (simulateQ (sha2RoleSpec vp).romImpl (query (spec := unifSpec + sha2RoleSpec vp)
      (.inr (.thash s k xs)) : OracleComp _ _)).run _ = _
    rw [simulateQ_romImpl_roleQuery]
    exact (id_map _).symm

theorem sha2Step_sig_dig (x : Sha2HmsgIn vp) (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache)
    (hinv : Sha2Inv p) (hb : ¬sha2Bad p) :
    ∃ φ : (sha2SubSpec vp).Range (.inr (.inl (.dig x))) ×
        (Sha2SimState vp × (sha2ExtSpec vp).QueryCache) →
        (sha2SubSpec vp).Range (.inr (.inl (.dig x))) × (sha2RoleSpec vp).QueryCache,
      (sha2W1SubImpl vp (.inr (.inl (.dig x)))).run (sha2View p) =ᵈ
          φ <$> (sha2TImpl vp true (.inr (.inl (.dig x)))).run p ∧
        ∀ z ∈ support ((sha2TImpl vp true (.inr (.inl (.dig x)))).run p),
          ¬sha2Bad z.2 → φ z = (z.1, sha2View z.2) := by
  refine sha2Step_role hinv hb (sha2DigRole vp x) (fun _ => ()) (fun _ => p.1) (fun _ => rfl) ?_ ?_
  · rw [sha2TImpl_run_sig]
    change _ <$> (simulateQ (sha2ExtSpec vp).romImpl ((extRole vp (sha2DigRole vp x) >>=
      fun _ => pure ()) >>= fun _ => pure ())).run p.2 = _
    rw [run_simulateQ_bind_pure_unit, run_simulateQ_bind_pure_unit, simulateQ_romImpl_extRole]
    simp only [Functor.map_map]
    exact Functor.map_map _ _ _
  · change (simulateQ (sha2RoleSpec vp).romImpl (hmsgQuery vp x.1 x.2.1 (x.2.2.1.toList ++ x.2.2.2)
      >>= fun _ => pure ())).run _ = _
    rw [run_simulateQ_bind_pure_unit, hmsgQuery_eq_roQuery]
    erw [simulateQ_romImpl_roQuery]
    rfl

theorem sha2Step_sig_inner (y : Sha2PrfIn vp) (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache)
    (hinv : Sha2Inv p) (hb : ¬sha2Bad p) :
    ∃ φ : (sha2SubSpec vp).Range (.inr (.inl (.inner y))) ×
        (Sha2SimState vp × (sha2ExtSpec vp).QueryCache) →
        (sha2SubSpec vp).Range (.inr (.inl (.inner y))) × (sha2RoleSpec vp).QueryCache,
      (sha2W1SubImpl vp (.inr (.inl (.inner y)))).run (sha2View p) =ᵈ
          φ <$> (sha2TImpl vp true (.inr (.inl (.inner y)))).run p ∧
        ∀ z ∈ support ((sha2TImpl vp true (.inr (.inl (.inner y)))).run p),
          ¬sha2Bad z.2 → φ z = (z.1, sha2View z.2) := by
  refine sha2Step_role hinv hb (.inner y.skPrf y.optRand y.msg) (fun _ => ()) (fun _ => p.1)
    (fun _ => rfl) ?_ ?_
  · rw [sha2TImpl_run_sig]
    change _ <$> (simulateQ (sha2ExtSpec vp).romImpl ((extRole vp (.inner y.skPrf y.optRand y.msg)
      >>= fun _ => pure ()) >>= fun _ => pure ())).run p.2 = _
    rw [run_simulateQ_bind_pure_unit, run_simulateQ_bind_pure_unit, simulateQ_romImpl_extRole]
    simp only [Functor.map_map]
    exact Functor.map_map _ _ _
  · change (simulateQ (sha2RoleSpec vp).romImpl (innerQuery vp y.skPrf y.optRand y.msg
      >>= fun _ => pure ())).run _ = _
    rw [run_simulateQ_bind_pure_unit]
    erw [innerQuery_eq_roQuery, simulateQ_romImpl_roQuery]
    rfl

/-- A simulator step that queries one role oracle and updates no answer. -/
theorem sha2TImpl_run_role_of_simRole {j : Sha2Role vp} {j₀ : Sha2Role vp}
    {p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache}
    (G : (sha2RoleSpec vp).Range j₀ → (sha2RoleSpec vp).Range j)
    (st' : (sha2RoleSpec vp).Range j₀ → Sha2SimState vp)
    (h : (sha2SimRole vp j).run p.1 = extRole vp j₀ >>= fun u => pure (G u, st' u)) :
    (sha2TImpl vp true (.inr (.inr j))).run p = (fun y => (G y.1, (st' y.1, y.2))) <$>
      ((sha2ExtSpec vp).randomOracle (.inl j₀)).run p.2 := by
  rw [sha2TImpl_run]
  change _ <$> (simulateQ (sha2ExtSpec vp).romImpl ((sha2SimRole vp j).run p.1)).run p.2 = _
  rw [h, bind_pure_comp, simulateQ_map, StateT.run_map, simulateQ_romImpl_extRole,
    Functor.map_map]
  rfl

/-- A role query of the role world is the lazy oracle at the role. -/
theorem sha2W1SubImpl_run_role (j : Sha2Role vp) (c : (sha2RoleSpec vp).QueryCache) :
    (sha2W1SubImpl vp (.inr (.inr j))).run c =
      (fun y => (y.1, y.2)) <$> ((sha2RoleSpec vp).randomOracle j).run c := by
  change (simulateQ (sha2RoleSpec vp).romImpl (query (spec := unifSpec + sha2RoleSpec vp)
    (.inr j) : OracleComp _ _)).run c = _
  rw [simulateQ_romImpl_roleQuery]
  exact (id_map _).symm

theorem sha2Step_sim_thash (s k xs) (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache)
    (hinv : Sha2Inv p) (hb : ¬sha2Bad p) :
    ∃ φ : (sha2SubSpec vp).Range (.inr (.inr (.thash s k xs))) ×
        (Sha2SimState vp × (sha2ExtSpec vp).QueryCache) →
        (sha2SubSpec vp).Range (.inr (.inr (.thash s k xs))) × (sha2RoleSpec vp).QueryCache,
      (sha2W1SubImpl vp (.inr (.inr (.thash s k xs)))).run (sha2View p) =ᵈ
          φ <$> (sha2TImpl vp true (.inr (.inr (.thash s k xs)))).run p ∧
        ∀ z ∈ support ((sha2TImpl vp true (.inr (.inr (.thash s k xs)))).run p),
          ¬sha2Bad z.2 → φ z = (z.1, sha2View z.2) :=
  sha2Step_role hinv hb (.thash s k xs) id (fun _ => p.1) (fun _ => rfl)
    (sha2TImpl_run_role_of_simRole id (fun _ => p.1) (by
      change (fun u => (u, p.1)) <$> extRole vp (.thash s k xs) = _
      rw [map_eq_bind_pure_comp]
      rfl))
    (sha2W1SubImpl_run_role _ _)

theorem sha2Step_sim_other (x) (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache)
    (hinv : Sha2Inv p) (hb : ¬sha2Bad p) :
    ∃ φ : (sha2SubSpec vp).Range (.inr (.inr (.other x))) ×
        (Sha2SimState vp × (sha2ExtSpec vp).QueryCache) →
        (sha2SubSpec vp).Range (.inr (.inr (.other x))) × (sha2RoleSpec vp).QueryCache,
      (sha2W1SubImpl vp (.inr (.inr (.other x)))).run (sha2View p) =ᵈ
          φ <$> (sha2TImpl vp true (.inr (.inr (.other x)))).run p ∧
        ∀ z ∈ support ((sha2TImpl vp true (.inr (.inr (.other x)))).run p),
          ¬sha2Bad z.2 → φ z = (z.1, sha2View z.2) :=
  sha2Step_role hinv hb (.other x) id (fun _ => p.1) (fun _ => rfl)
    (sha2TImpl_run_role_of_simRole id (fun _ => p.1) (by
      change (fun u => (u, p.1)) <$> extRole vp (.other x) = _
      rw [map_eq_bind_pure_comp]
      rfl))
    (sha2W1SubImpl_run_role _ _)

/-- The simulator's state after an inner HMAC answer `e` for `(opt_rand, M)` under the key `k`. -/
@[expose] def sha2RevIUpd (st : Sha2SimState vp) (k o : Bytes vp.params.n) (msg : List Byte)
    (e : Bytes (sha2Dl vp)) : Sha2SimState vp :=
  if st.revI (k, e) = none then { st with revI := Function.update st.revI (k, e) (some (o, msg)) }
  else st

theorem sha2SimRole_inner_run (k o : Bytes vp.params.n) (msg : List Byte) (st : Sha2SimState vp) :
    (sha2SimRole vp (.inner k o msg)).run st =
      extRole vp (.inner k o msg) >>= fun e => pure (e, sha2RevIUpd st k o msg e) := by
  simp only [sha2SimRole, StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self, bind_assoc,
    pure_bind, StateT.run_get]
  refine bind_congr fun e => ?_
  by_cases h : st.revI (k, e) = none <;> simp [h, sha2RevIUpd] <;> rfl

theorem sha2Step_sim_inner (k o msg) (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache)
    (hinv : Sha2Inv p) (hb : ¬sha2Bad p) :
    ∃ φ : (sha2SubSpec vp).Range (.inr (.inr (.inner k o msg))) ×
        (Sha2SimState vp × (sha2ExtSpec vp).QueryCache) →
        (sha2SubSpec vp).Range (.inr (.inr (.inner k o msg))) × (sha2RoleSpec vp).QueryCache,
      (sha2W1SubImpl vp (.inr (.inr (.inner k o msg)))).run (sha2View p) =ᵈ
          φ <$> (sha2TImpl vp true (.inr (.inr (.inner k o msg)))).run p ∧
        ∀ z ∈ support ((sha2TImpl vp true (.inr (.inr (.inner k o msg)))).run p),
          ¬sha2Bad z.2 → φ z = (z.1, sha2View z.2) :=
  sha2Step_role hinv hb (.inner k o msg) id (sha2RevIUpd p.1 k o msg)
    (fun e => by unfold sha2RevIUpd; split_ifs <;> rfl)
    (sha2TImpl_run_role_of_simRole id _ (sha2SimRole_inner_run k o msg p.1))
    (sha2W1SubImpl_run_role _ _)

end SLHDSA.Security
