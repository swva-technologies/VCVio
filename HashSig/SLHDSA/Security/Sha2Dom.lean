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
  memoInner : ∀ k o msg, p.1.memo (.inner k o msg) = none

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
        ((if extra then sha2SigExtra vp q else pure ()) >>= fun _ => sha2SigBase vp q)).run p.2 :=
    by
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

/-- A query of a lazy random oracle at a point it does not hold, then a continuation. -/
theorem randomOracle_run_bind_of_none {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t, SampleableType (spec.Range t)] {β : Type} {c : spec.QueryCache} {t : ι}
    (h : c t = none) (K : spec.Range t × spec.QueryCache → ProbComp β) :
    (spec.randomOracle t).run c >>= K = ($ᵗ spec.Range t) >>= fun u => K (u, c.cacheQuery t u) := by
  rw [randomOracle.run_eq, h]
  simp only [bind_assoc, pure_bind]

/-! ## The steps that query one role oracle -/

/-- The signer's tweakable-hash step of the simulated world. -/
theorem sha2TImpl_run_sig_thash (s k xs) (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp true (.inr (.inl (.thash s k xs)))).run p = (fun y => (id y.1, (p.1, y.2))) <$>
      ((sha2ExtSpec vp).randomOracle (.inl (.thash s k xs))).run p.2 := by
  rw [sha2TImpl_run_sig]
  change _ <$> (simulateQ (sha2ExtSpec vp).romImpl (extRole vp (.thash s k xs))).run p.2 = _
  rw [simulateQ_romImpl_extRole]
  rfl

/-- The signer's digest step of the simulated world: the digest string queried. -/
theorem sha2TImpl_run_sig_dig (x : Sha2HmsgIn vp)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp true (.inr (.inl (.dig x)))).run p = (fun y => ((), (p.1, y.2))) <$>
      ((sha2ExtSpec vp).randomOracle (.inl (sha2DigRole vp x))).run p.2 := by
  rw [sha2TImpl_run_sig]
  change _ <$> (simulateQ (sha2ExtSpec vp).romImpl ((extRole vp (sha2DigRole vp x) >>=
    fun _ => pure ()) >>= fun _ => pure ())).run p.2 = _
  rw [run_simulateQ_bind_pure_unit, run_simulateQ_bind_pure_unit, simulateQ_romImpl_extRole]
  simp only [Functor.map_map]
  exact Functor.map_map _ _ _

/-- The signer's inner HMAC step of the simulated world: the inner string queried. -/
theorem sha2TImpl_run_sig_inner (y : Sha2PrfIn vp)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp true (.inr (.inl (.inner y)))).run p = (fun y => ((), (p.1, y.2))) <$>
      ((sha2ExtSpec vp).randomOracle (.inl (.inner y.skPrf y.optRand y.msg))).run p.2 := by
  rw [sha2TImpl_run_sig]
  change _ <$> (simulateQ (sha2ExtSpec vp).romImpl ((extRole vp (.inner y.skPrf y.optRand y.msg)
    >>= fun _ => pure ()) >>= fun _ => pure ())).run p.2 = _
  rw [run_simulateQ_bind_pure_unit, run_simulateQ_bind_pure_unit, simulateQ_romImpl_extRole]
  simp only [Functor.map_map]
  exact Functor.map_map _ _ _

theorem sha2Step_sig_thash (s k xs) (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache)
    (hinv : Sha2Inv p) (hb : ¬sha2Bad p) :
    ∃ φ : (sha2SubSpec vp).Range (.inr (.inl (.thash s k xs))) ×
        (Sha2SimState vp × (sha2ExtSpec vp).QueryCache) →
        (sha2SubSpec vp).Range (.inr (.inl (.thash s k xs))) × (sha2RoleSpec vp).QueryCache,
      (sha2W1SubImpl vp (.inr (.inl (.thash s k xs)))).run (sha2View p) =ᵈ
          φ <$> (sha2TImpl vp true (.inr (.inl (.thash s k xs)))).run p ∧
        ∀ z ∈ support ((sha2TImpl vp true (.inr (.inl (.thash s k xs)))).run p),
          ¬sha2Bad z.2 → φ z = (z.1, sha2View z.2) := by
  refine sha2Step_role hinv hb (.thash s k xs) id (fun _ => p.1) (fun _ => rfl)
    (sha2TImpl_run_sig_thash s k xs p) ?_
  change (simulateQ (sha2RoleSpec vp).romImpl (query (spec := unifSpec + sha2RoleSpec vp)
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
  refine sha2Step_role hinv hb (sha2DigRole vp x) (fun _ => ()) (fun _ => p.1) (fun _ => rfl)
    (sha2TImpl_run_sig_dig x p) ?_
  change (simulateQ (sha2RoleSpec vp).romImpl (hmsgQuery vp x.1 x.2.1 (x.2.2.1.toList ++ x.2.2.2)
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
    (fun _ => rfl) (sha2TImpl_run_sig_inner y p) ?_
  change (simulateQ (sha2RoleSpec vp).romImpl (innerQuery vp y.skPrf y.optRand y.msg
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

/-! ## New `PRF_msg` values -/

/-- Block sources read only the role oracles, the parts and the rests. -/
theorem sha2BlkSrc_congr {E E' : (sha2ExtSpec vp).QueryCache}
    (h₁ : ∀ j, E' (.inl j) = E (.inl j)) (h₂ : ∀ i, E' (.inr (.inl i)) = E (.inr (.inl i)))
    (h₃ : ∀ i, E' (.inr (.inr (.inl i))) = E (.inr (.inr (.inl i)))) (j : Sha2Role vp)
    (v : (sha2RoleSpec vp).Range j) : Sha2BlkSrc E' j v ↔ Sha2BlkSrc E j v := by
  cases j <;> simp only [Sha2BlkSrc, h₁, h₂, h₃]

/-- `PRF_msg` sources read only the role oracles and `PRF_msg`. -/
theorem sha2OutSrc_congr {E E' : (sha2ExtSpec vp).QueryCache}
    (h₁ : ∀ j, E' (.inl j) = E (.inl j))
    (h₄ : ∀ y, E' (.inr (.inr (.inr y))) = E (.inr (.inr (.inr y)))) (j : Sha2Role vp)
    (v : (sha2RoleSpec vp).Range j) : Sha2OutSrc E' j v ↔ Sha2OutSrc E j v := by
  cases j <;> simp only [Sha2OutSrc, h₁, h₄]

/-- **A new `PRF_msg` value** of an input whose inner digest `e` is drawn adds exactly the outer
string at `e`. -/
theorem sha2Src_pr_add {st : Sha2SimState vp} {E : (sha2ExtSpec vp).QueryCache}
    {y : Sha2PrfIn vp} {e : Bytes (sha2Dl vp)} (w : Bytes vp.params.n)
    (h₀ : E (.inr (.inr (.inr y))) = none)
    (he : E (.inl (.inner y.skPrf y.optRand y.msg)) = some e) (j : Sha2Role vp)
    (v : (sha2RoleSpec vp).Range j) :
    Sha2Src (st, E.cacheQuery (.inr (.inr (.inr y))) w) j v ↔
      Sha2Src (st, E) j v ∨
        (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨.outer y.skPrf e, w⟩ := by
  have hE : ∀ j, (E.cacheQuery (.inr (.inr (.inr y))) w) (.inl j) = E (.inl j) :=
    fun j => QueryCache.cacheQuery_of_ne _ _ (by simp)
  have hB : Sha2BlkSrc (E.cacheQuery (.inr (.inr (.inr y))) w) j v ↔ Sha2BlkSrc E j v :=
    sha2BlkSrc_congr hE (fun i => QueryCache.cacheQuery_of_ne _ _ (by simp))
      (fun i => QueryCache.cacheQuery_of_ne _ _ (by simp)) j v
  have hO : Sha2OutSrc (E.cacheQuery (.inr (.inr (.inr y))) w) j v ↔
      Sha2OutSrc E j v ∨
        (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨.outer y.skPrf e, w⟩ := by
    cases j with
    | outer k e' =>
        constructor
        · rintro ⟨o, msg, he', hp⟩
          rw [hE] at he'
          by_cases hy : (⟨k, o, msg⟩ : Sha2PrfIn vp) = y
          · subst hy
            rw [QueryCache.cacheQuery_self] at hp
            have hee : e' = e := Option.some.inj (he'.symm.trans he)
            subst hee
            cases hp
            exact Or.inr rfl
          · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hy)] at hp
            exact Or.inl ⟨o, msg, he', hp⟩
        · rintro (⟨o, msg, he', hp⟩ | heq)
          · exact ⟨o, msg, by rw [hE]; exact he', cacheQuery_apply_of_some_of_none h₀ w hp⟩
          · have h1 := congrArg Sigma.fst heq
            simp only at h1
            obtain ⟨rfl, rfl⟩ := h1
            have hv := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
            subst hv
            refine ⟨y.optRand, y.msg, by rw [hE]; exact he, ?_⟩
            exact QueryCache.cacheQuery_self _ _ _
    | _ => exact ⟨fun h => h.elim,
        fun h => h.elim (fun h => h.elim) fun h => by cases congrArg Sigma.fst h⟩
  simp only [sha2Src_iff, hE, hB, hO]
  tauto

/-- **A new part and rest of an MGF1 block** whose digest `d` is in the role oracle add exactly
the block's MGF1 string. -/
theorem sha2Src_blk_add {st : Sha2SimState vp} {E : (sha2ExtSpec vp).QueryCache}
    {x : Sha2HmsgIn vp} {c : ℕ} (hc : c < sha2MgfBlocks vp) {d : Bytes (sha2Dl vp)}
    (a : Bytes (sha2SliceLen vp c)) (b : Bytes (sha2Dl vp - sha2SliceLen vp c))
    (hbl : E (.inr (.inl (x, c))) = none) (htl : E (.inr (.inr (.inl (x, c)))) = none)
    (hd : E (.inl (sha2DigRole vp x)) = some d) (j : Sha2Role vp)
    (v : (sha2RoleSpec vp).Range j) :
    Sha2Src (st, (E.cacheQuery (.inr (.inr (.inl (x, c)))) b).cacheQuery (.inr (.inl (x, c))) a)
        j v ↔
      Sha2Src (st, E) j v ∨ (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) =
        ⟨sha2BlkRole vp x d c, sha2BlkVal vp a b⟩ := by
  have hbl₁ : (E.cacheQuery (.inr (.inr (.inl (x, c)))) b) (.inr (.inl (x, c))) = none := by
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    exact hbl
  have hE : ∀ j, ((E.cacheQuery (.inr (.inr (.inl (x, c)))) b).cacheQuery (.inr (.inl (x, c))) a)
      (.inl j) = E (.inl j) := fun j => by
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_of_ne _ _ (by simp)]
  have hP : ∀ y, ((E.cacheQuery (.inr (.inr (.inl (x, c)))) b).cacheQuery (.inr (.inl (x, c))) a)
      (.inr (.inr (.inr y))) = E (.inr (.inr (.inr y))) := fun y => by
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_of_ne _ _ (by simp)]
  have hO := sha2OutSrc_congr hE hP j v
  have hB : Sha2BlkSrc ((E.cacheQuery (.inr (.inr (.inl (x, c)))) b).cacheQuery
      (.inr (.inl (x, c))) a) j v ↔ Sha2BlkSrc E j v ∨
        (⟨j, v⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) =
          ⟨sha2BlkRole vp x d c, sha2BlkVal vp a b⟩ := by
    cases j with
    | hmsg r s rest =>
        constructor
        · rintro ⟨x', c', d', a', b', rfl, rfl, hc', rfl, hd', ha', hb', rfl⟩
          rw [hE] at hd'
          by_cases hi : (x', c') = (x, c)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
            rw [QueryCache.cacheQuery_self] at ha'
            rw [QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_self] at hb'
            obtain rfl := Option.some.inj ha'
            obtain rfl := Option.some.inj hb'
            obtain rfl := Option.some.inj (hd'.symm.trans hd)
            exact Or.inr rfl
          · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hi)] at ha'
            rw [QueryCache.cacheQuery_of_ne _ _ (by simp),
              QueryCache.cacheQuery_of_ne _ _ (by simpa using hi)] at hb'
            exact Or.inl ⟨x', c', d', a', b', rfl, rfl, hc', rfl, hd', ha', hb', rfl⟩
        · rintro (⟨x', c', d', a', b', hr, hs, hc', hrest, hd', ha', hb', hv⟩ | heq)
          · exact ⟨x', c', d', a', b', hr, hs, hc', hrest, by rw [hE]; exact hd',
              cacheQuery_apply_of_some_of_none hbl₁ a (cacheQuery_apply_of_some_of_none htl b ha'),
              cacheQuery_apply_of_some_of_none hbl₁ a (cacheQuery_apply_of_some_of_none htl b hb'),
              hv⟩
          · have h1 := congrArg Sigma.fst heq
            simp only [sha2BlkRole, Sha2Role.hmsg.injEq] at h1
            obtain ⟨rfl, rfl, rfl⟩ := h1
            have hv := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
            subst hv
            refine ⟨x, c, d, a, b, rfl, rfl, hc, rfl, by rw [hE]; exact hd,
              QueryCache.cacheQuery_self _ _ _, ?_, rfl⟩
            rw [QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_self]
    | _ => exact ⟨fun h => h.elim,
        fun h => h.elim (fun h => h.elim) fun h => by cases congrArg Sigma.fst h⟩
  simp only [sha2Src_iff, hE, hB, hO]
  tauto

/-! ## Domination of single steps -/

/-- **A step of the simulated world is dominated by a step of the role world**: every event of
the answer and the view of a non-bad post-state is at most as likely as in the role world. -/
@[expose] def Sha2StepDom {α : Type}
    (mT : ProbComp (α × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)))
    (mW : ProbComp (α × (sha2RoleSpec vp).QueryCache)) : Prop :=
  ∀ Q : α × (sha2RoleSpec vp).QueryCache → Prop,
    Pr{let z ← mT}[Q (z.1, sha2View z.2) ∧ ¬sha2Bad z.2] ≤ Pr{let z ← mW}[Q z]

namespace Sha2StepDom

variable {α β : Type}

/-- A coupling map that reads non-bad outcomes as their answer and view gives domination. -/
theorem of_map {mT : ProbComp (α × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache))}
    {mW : ProbComp (α × (sha2RoleSpec vp).QueryCache)}
    (h : ∃ φ : α × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache) →
        α × (sha2RoleSpec vp).QueryCache,
      mW =ᵈ φ <$> mT ∧ ∀ z ∈ support mT, ¬sha2Bad z.2 → φ z = (z.1, sha2View z.2)) :
    Sha2StepDom mT mW := by
  intro Q
  obtain ⟨φ, he, hφ⟩ := h
  calc Pr{let z ← mT}[Q (z.1, sha2View z.2) ∧ ¬sha2Bad z.2]
      ≤ Pr{let z ← mT}[Q (φ z)] :=
        prEvent_mono_of_support _ _ _ fun z hz hq => by rw [hφ z hz hq.2]; exact hq.1
    _ = Pr{let z ← mW}[Q z] := by rw [he.prEvent_eq, prEvent_map]

/-- Domination survives a common first draw. -/
theorem bind (μ : ProbComp β)
    {KT : β → ProbComp (α × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache))}
    {KW : β → ProbComp (α × (sha2RoleSpec vp).QueryCache)}
    (h : ∀ b ∈ support μ, Sha2StepDom (KT b) (KW b)) : Sha2StepDom (μ >>= KT) (μ >>= KW) :=
  fun Q => prEvent_bind_mono_of_forall_le_of_support μ KT KW _ _ fun b hb => h b hb Q

/-- Domination respects equality in distribution. -/
theorem congr {mT mT' : ProbComp (α × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache))}
    {mW mW' : ProbComp (α × (sha2RoleSpec vp).QueryCache)} (hT : mT =ᵈ mT') (hW : mW =ᵈ mW')
    (h : Sha2StepDom mT mW) : Sha2StepDom mT' mW' := fun Q => by
  rw [← hT.prEvent_eq, ← hW.prEvent_eq]
  exact h Q

end Sha2StepDom

namespace Sha2StepDom

variable {α : Type} {p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache}

/-- **A step that changes no source** and answers as the role world does is dominated. -/
theorem of_same {a : α} {p' : Sha2SimState vp × (sha2ExtSpec vp).QueryCache}
    (hsrc : ∀ j w, Sha2Src p' j w ↔ Sha2Src p j w) :
    Sha2StepDom (pure (a, p')) (pure (a, sha2View p)) :=
  of_map ⟨fun _ => (a, sha2View p), by simp only [map_pure]; exact EvalDistEq.rfl,
    fun z hz _ => by
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp only [sha2View_eq_of_src_iff hsrc]⟩

/-- **A step that draws one value**, its only new source, at a role string `j₀` that the role
world queries with the same answer map, is dominated. -/
theorem of_draw (hb : ¬sha2Bad p) {j₀ : Sha2Role vp} (G : (sha2RoleSpec vp).Range j₀ → α)
    (p' : (sha2RoleSpec vp).Range j₀ → Sha2SimState vp × (sha2ExtSpec vp).QueryCache)
    (hsrc : ∀ u j w, Sha2Src (p' u) j w ↔ Sha2Src p j w ∨
      (⟨j, w⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨j₀, u⟩) :
    Sha2StepDom ((fun u => (G u, p' u)) <$> ($ᵗ (sha2RoleSpec vp).Range j₀))
      ((fun y => (G y.1, y.2)) <$> ((sha2RoleSpec vp).randomOracle j₀).run (sha2View p)) := by
  rw [randomOracle.run_eq]
  cases hw : sha2View p j₀ with
  | some w =>
      have hsw : Sha2Src p j₀ w := srcCache_apply_eq_some hw
      refine of_map ⟨fun _ => (G w, sha2View p), ?_, ?_⟩
      · simp only [map_pure]
        exact (EvalDistEq.map_const _ _).symm
      · intro z hz hbz
        simp only [support_map, Set.mem_image] at hz
        obtain ⟨u, -, rfl⟩ := hz
        obtain ⟨huw, hview⟩ := sha2View_eq_of_src_add_of_src (hsrc u) hsw hbz
        subst huw
        simp only [hview]
  | none =>
      have hnone : ∀ w, ¬Sha2Src p j₀ w := fun w hsw => by
        rw [sha2View_apply_of_src hb hsw] at hw
        cases hw
      refine of_map ⟨fun z => (z.1, sha2View z.2), ?_, fun _ _ _ => rfl⟩
      have hview : ∀ u, sha2View (p' u) = (sha2View p).cacheQuery j₀ u :=
        fun u => sha2View_eq_cacheQuery (hsrc u) (not_sha2Bad_of_src_add (hsrc u) hb hnone)
      simp only [Functor.map_map, hview, bind_pure_comp]
      exact EvalDistEq.rfl

/-- A step whose outcomes are all bad is dominated by any step. -/
theorem of_forall_bad {mT : ProbComp (α × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache))}
    (mW : ProbComp (α × (sha2RoleSpec vp).QueryCache)) (h : ∀ z ∈ support mT, sha2Bad z.2) :
    Sha2StepDom mT mW := fun Q =>
  calc Pr{let z ← mT}[Q (z.1, sha2View z.2) ∧ ¬sha2Bad z.2]
      ≤ Pr{let _z ← mT}[False] := prEvent_mono_of_support _ _ _ fun z hz hq => hq.2 (h z hz)
    _ = 0 := by simp
    _ ≤ _ := zero_le

/-- **A step that first draws one value**, its only new source, at a role string `j₀` that the
role world queries first, then continues in dominated steps, is dominated. Bad states must stay
bad in the continuation. -/
theorem of_draw_bind (hb : ¬sha2Bad p) {j₀ : Sha2Role vp}
    (p' : (sha2RoleSpec vp).Range j₀ → Sha2SimState vp × (sha2ExtSpec vp).QueryCache)
    (hsrc : ∀ u j w, Sha2Src (p' u) j w ↔ Sha2Src p j w ∨
      (⟨j, w⟩ : (j : Sha2Role vp) × (sha2RoleSpec vp).Range j) = ⟨j₀, u⟩)
    (KT : (sha2RoleSpec vp).Range j₀ →
      ProbComp (α × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)))
    (KW : (sha2RoleSpec vp).Range j₀ × (sha2RoleSpec vp).QueryCache →
      ProbComp (α × (sha2RoleSpec vp).QueryCache))
    (hbad : ∀ u, sha2Bad (p' u) → ∀ z ∈ support (KT u), sha2Bad z.2)
    (h : ∀ u, ¬sha2Bad (p' u) → Sha2StepDom (KT u) (KW (u, sha2View (p' u)))) :
    Sha2StepDom (($ᵗ (sha2RoleSpec vp).Range j₀) >>= KT)
      (((sha2RoleSpec vp).randomOracle j₀).run (sha2View p) >>= KW) := by
  cases hw : sha2View p j₀ with
  | some w =>
      have hsw : Sha2Src p j₀ w := srcCache_apply_eq_some hw
      rw [randomOracle.run_eq, hw, pure_bind]
      intro Q
      refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ => ?_
      by_cases hbu : sha2Bad (p' u)
      · exact of_forall_bad _ (hbad u hbu) Q
      · obtain ⟨rfl, hview⟩ := sha2View_eq_of_src_add_of_src (hsrc u) hsw hbu
        have := h u hbu Q
        rwa [hview] at this
  | none =>
      have hnone : ∀ w, ¬Sha2Src p j₀ w := fun w hsw => by
        rw [sha2View_apply_of_src hb hsw] at hw
        cases hw
      rw [randomOracle_run_bind_of_none hw]
      refine bind _ fun u _ => ?_
      have hbu := not_sha2Bad_of_src_add (hsrc u) hb hnone
      rw [← sha2View_eq_cacheQuery (hsrc u) hbu]
      exact h u hbu

end Sha2StepDom

/-! ## The `PRF_msg` step of the signer -/

/-- The sources at an inner string are the role oracle there. -/
theorem sha2Src_inner_iff {p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache} (hinv : Sha2Inv p)
    (k o : Bytes vp.params.n) (msg : List Byte) (w : Bytes (sha2Dl vp)) :
    Sha2Src p (.inner k o msg) w ↔ p.2 (.inl (.inner k o msg)) = some w := by
  simp only [Sha2Src, hinv.memoInner, reduceCtorEq, false_or]
  exact ⟨fun h => h.elim id fun h => h.elim False.elim False.elim, Or.inl⟩

/-- The `PRF_msg` step of the signer once the inner digest `e` is drawn. -/
theorem sha2StepDom_pr_of_inner (k o : Bytes vp.params.n) (msg : List Byte) {st : Sha2SimState vp}
    {E : (sha2ExtSpec vp).QueryCache} (hb : ¬sha2Bad (st, E)) {e : Bytes (sha2Dl vp)}
    (hE : E (.inl (.inner k o msg)) = some e) :
    Sha2StepDom ((fun z => (z.1, (st, z.2))) <$>
        ((sha2ExtSpec vp).randomOracle (.inr (.inr (.inr ⟨k, o, msg⟩)))).run E)
      (((sha2RoleSpec vp).randomOracle (.outer k e)).run (sha2View (st, E))) := by
  rw [randomOracle.run_eq (spec₀ := sha2ExtSpec vp)]
  cases hP : E (.inr (.inr (.inr ⟨k, o, msg⟩))) with
  | some w =>
      have hv : sha2View (st, E) (.outer k e) = some w :=
        sha2View_apply_of_src hb (Or.inr (Or.inr (Or.inr ⟨o, msg, hE, hP⟩)))
      rw [randomOracle.run_eq, hv]
      exact Sha2StepDom.of_same fun _ _ => Iff.rfl
  | none =>
      have h := Sha2StepDom.of_draw hb (j₀ := .outer k e) id
        (fun u => (st, E.cacheQuery (.inr (.inr (.inr ⟨k, o, msg⟩))) u))
        (fun u => sha2Src_pr_add u hP hE)
      refine Sha2StepDom.congr ?_ ?_ h
      · change _ =ᵈ (fun z => (z.1, (st, z.2))) <$>
          (($ᵗ (sha2ExtSpec vp).Range (.inr (.inr (.inr ⟨k, o, msg⟩)))) >>= fun u =>
            pure (u, E.cacheQuery (.inr (.inr (.inr ⟨k, o, msg⟩))) u))
        rw [map_bind, map_eq_bind_pure_comp]
        exact EvalDistEq.rfl
      · have hid : (fun y : (sha2RoleSpec vp).Range (.outer k e) × (sha2RoleSpec vp).QueryCache =>
            (id y.1, y.2)) <$>
              ((sha2RoleSpec vp).randomOracle (.outer k e)).run (sha2View (st, E)) =
            ((sha2RoleSpec vp).randomOracle (.outer k e)).run (sha2View (st, E)) := id_map _
        rw [hid]
        exact EvalDistEq.rfl

/-- The signer's `PRF_msg` step of the simulated world: the inner string, then `PRF_msg`. -/
theorem sha2TImpl_run_sig_outer (k o : Bytes vp.params.n) (msg : List Byte)
    (st : Sha2SimState vp) (E : (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp true (.inr (.inl (.outer ⟨k, o, msg⟩)))).run (st, E) =
    ((sha2ExtSpec vp).randomOracle (.inl (.inner k o msg))).run E >>= fun a =>
      (fun z => (z.1, (st, z.2))) <$>
        ((sha2ExtSpec vp).randomOracle (.inr (.inr (.inr ⟨k, o, msg⟩)))).run a.2 := by
  rw [sha2TImpl_run_sig]
  change _ <$> (simulateQ (sha2ExtSpec vp).romImpl ((extRole vp (.inner k o msg)
    >>= fun _ => pure ()) >>= fun _ => extPr vp ⟨k, o, msg⟩)).run E = _
  rw [simulateQ_bind, StateT.run_bind, run_simulateQ_bind_pure_unit, simulateQ_romImpl_extRole,
    bind_map_left]
  refine (map_bind _ _ _).trans (bind_congr fun a => ?_)
  erw [simulateQ_romImpl_roQuery]
  rfl

theorem sha2StepDom_sig_outer (k o : Bytes vp.params.n) (msg : List Byte)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache)
    (hinv : Sha2Inv p) (hb : ¬sha2Bad p) :
    Sha2StepDom ((sha2TImpl vp true (.inr (.inl (.outer ⟨k, o, msg⟩)))).run p)
      ((sha2W1SubImpl vp (.inr (.inl (.outer ⟨k, o, msg⟩)))).run (sha2View p)) := by
  obtain ⟨st, E⟩ := p
  have hT := sha2TImpl_run_sig_outer k o msg st E
  have hW : (sha2W1SubImpl vp (.inr (.inl (.outer ⟨k, o, msg⟩)))).run (sha2View (st, E)) =
      ((sha2RoleSpec vp).randomOracle (.inner k o msg)).run (sha2View (st, E)) >>=
        fun a => ((sha2RoleSpec vp).randomOracle (.outer k a.1)).run a.2 := by
    change (simulateQ (sha2RoleSpec vp).romImpl (innerQuery vp k o msg >>=
      fun e => outerQuery vp k e)).run _ = _
    rw [simulateQ_bind, StateT.run_bind]
    erw [innerQuery_eq_roQuery, simulateQ_romImpl_roQuery]
    refine bind_congr fun a => ?_
    erw [outerQuery_eq_roQuery, simulateQ_romImpl_roQuery]
    rfl
  rw [hT, hW]
  cases hE : E (.inl (.inner k o msg)) with
  | some e =>
      have hv : sha2View (st, E) (.inner k o msg) = some e :=
        sha2View_apply_of_src hb ((sha2Src_inner_iff hinv _ _ _ _).2 hE)
      rw [randomOracle.run_eq (spec₀ := sha2ExtSpec vp) _ E,
        randomOracle.run_eq (spec₀ := sha2RoleSpec vp) _ (sha2View (st, E))]
      simp only [hE, hv, pure_bind]
      exact sha2StepDom_pr_of_inner k o msg hb hE
  | none =>
      have hnone : ∀ w, ¬Sha2Src (st, E) (.inner k o msg) w := fun w h => by
        rw [(sha2Src_inner_iff hinv _ _ _ _).1 h] at hE
        cases hE
      have hv : sha2View (st, E) (.inner k o msg) = none :=
        srcCache_apply_of_forall_not hnone
      rw [randomOracle_run_bind_of_none hE]
      erw [randomOracle_run_bind_of_none hv]
      refine Sha2StepDom.bind _ fun e _ => ?_
      have hsrc := sha2Src_role_add (st' := st)
        (show (sha2RoleSpec vp).Range (.inner k o msg) from e) rfl hinv hE
      have hb₁ := not_sha2Bad_of_src_add hsrc hb hnone
      rw [← sha2View_eq_cacheQuery hsrc hb₁]
      exact sha2StepDom_pr_of_inner k o msg hb₁ (QueryCache.cacheQuery_self _ _ _)

/-! ## Sources only grow -/

/-- A query of a lazy random oracle keeps every cached answer. -/
theorem cache_mono_of_mem_support_randomOracle_run {ι : Type} [DecidableEq ι]
    {spec : OracleSpec ι} [∀ t, SampleableType (spec.Range t)] {t : ι} {c : spec.QueryCache}
    {z : spec.Range t × spec.QueryCache} (hz : z ∈ support ((spec.randomOracle t).run c))
    {t' : ι} {v : spec.Range t'} (h : c t' = some v) : z.2 t' = some v := by
  rw [randomOracle.run_eq] at hz
  cases hct : c t with
  | some u =>
      rw [hct] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact h
  | none =>
      rw [hct] at hz
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact cacheQuery_apply_of_some_of_none hct u h

/-- More cached answers keep every source. -/
theorem sha2Src_mono {st : Sha2SimState vp} {E E' : (sha2ExtSpec vp).QueryCache}
    (h : ∀ t (v : (sha2ExtSpec vp).Range t), E t = some v → E' t = some v) {j : Sha2Role vp}
    {v : (sha2RoleSpec vp).Range j} (hs : Sha2Src (st, E) j v) : Sha2Src (st, E') j v := by
  rcases hs with h₁ | h₂ | h₃ | h₄
  · exact Or.inl (h _ _ h₁)
  · exact Or.inr (Or.inl h₂)
  · refine Or.inr (Or.inr (Or.inl ?_))
    cases j with
    | hmsg r s rest =>
        obtain ⟨x, c, d, a, b, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := h₃
        exact ⟨x, c, d, a, b, e₁, e₂, e₃, e₄, h _ _ e₅, h _ _ e₆, h _ _ e₇, e₈⟩
    | _ => exact h₃.elim
  · refine Or.inr (Or.inr (Or.inr ?_))
    cases j with
    | outer k e =>
        obtain ⟨o, msg, e₁, e₂⟩ := h₄
        exact ⟨o, msg, h _ _ e₁, h _ _ e₂⟩
    | _ => exact h₄.elim

/-- More cached answers keep a bad state bad. -/
theorem sha2Bad_mono {st : Sha2SimState vp} {E E' : (sha2ExtSpec vp).QueryCache}
    (h : ∀ t (v : (sha2ExtSpec vp).Range t), E t = some v → E' t = some v)
    (hb : sha2Bad (st, E)) : sha2Bad (st, E') := by
  obtain ⟨j, v, v', hv, hv', hne⟩ := hb
  exact ⟨j, v, v', sha2Src_mono h hv, sha2Src_mono h hv', hne⟩

/-! ## The MGF1 block step of the signer -/

/-- A query of a lazy random oracle at a point it holds, then a continuation. -/
theorem randomOracle_run_bind_of_some {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t, SampleableType (spec.Range t)] {β : Type} {c : spec.QueryCache} {t : ι}
    {u : spec.Range t} (h : c t = some u) (K : spec.Range t × spec.QueryCache → ProbComp β) :
    (spec.randomOracle t).run c >>= K = K (u, c) := by
  rw [randomOracle.run_eq, h, pure_bind]

/-- An MGF1 block as its part and its rest. -/
@[expose] def sha2BlkEquiv (c : ℕ) :
    Bytes (sha2Dl vp) ≃ Bytes (sha2SliceLen vp c) × Bytes (sha2Dl vp - sha2SliceLen vp c) where
  toFun u := (prefixBytes _ u, bytesOfList _ (u.toList.drop (sha2SliceLen vp c)))
  invFun ab := sha2BlkVal vp ab.1 ab.2
  left_inv u := by
    have hs : sha2SliceLen vp c ≤ sha2Dl vp := min_le_left _ _
    have hl : (u.toList.drop (sha2SliceLen vp c)).length = sha2Dl vp - sha2SliceLen vp c := by
      simp
    simp only [sha2BlkVal, toList_prefixBytes_of_le hs, toList_bytesOfList_of_le hl.ge,
      List.take_of_length_le hl.le, List.take_append_drop, bytesOfList_toList]
  right_inv := fun ⟨a, b⟩ => by
    have hs : sha2SliceLen vp c ≤ sha2Dl vp := min_le_left _ _
    have hl : (a.toList ++ b.toList).length = sha2Dl vp := by simp; omega
    simp only [sha2BlkVal, prefixBytes, toList_bytesOfList_of_le hl.ge,
      List.take_of_length_le hl.le]
    rw [bytesOfList_append_of_length_eq (by simp), List.drop_left' (by simp), bytesOfList_toList,
      bytesOfList_toList]

/-- The part of a block assembled from a part and a rest is that part. -/
theorem prefixBytes_sha2BlkVal {c : ℕ} (a : Bytes (sha2SliceLen vp c))
    (b : Bytes (sha2Dl vp - sha2SliceLen vp c)) :
    prefixBytes (sha2SliceLen vp c) (sha2BlkVal vp a b) = a :=
  congrArg Prod.fst ((sha2BlkEquiv (vp := vp) c).right_inv (a, b))

/-- The signer's block step once the digest `d` of its input is in the role oracle. -/
theorem sha2StepDom_blk_of_dig (x : Sha2HmsgIn vp) {c : ℕ} (hc : c < sha2MgfBlocks vp)
    {d : Bytes (sha2Dl vp)} {st : Sha2SimState vp} {E : (sha2ExtSpec vp).QueryCache}
    (hb : ¬sha2Bad (st, E)) (hd : E (.inl (sha2DigRole vp x)) = some d)
    (hbt : (E (.inr (.inl (x, c)))).isSome = (E (.inr (.inr (.inl (x, c))))).isSome) :
    Sha2StepDom (((sha2ExtSpec vp).randomOracle (.inr (.inr (.inl (x, c))))).run E >>= fun b =>
        (fun z => (z.1, (st, z.2))) <$>
          ((sha2ExtSpec vp).randomOracle (.inr (.inl (x, c)))).run b.2)
      (((sha2RoleSpec vp).randomOracle (sha2BlkRole vp x d c)).run (sha2View (st, E)) >>=
        fun b => pure (prefixBytes (sha2SliceLen vp c) b.1, b.2)) := by
  let e := sha2BlkEquiv (vp := vp) c
  cases hA : E (.inr (.inl (x, c))) with
  | some a =>
      obtain ⟨b, hB⟩ : ∃ b, E (.inr (.inr (.inl (x, c)))) = some b := by
        rw [hA] at hbt
        exact Option.isSome_iff_exists.1 hbt.symm
      have hv : sha2View (st, E) (sha2BlkRole vp x d c) = some (sha2BlkVal vp a b) :=
        sha2View_apply_of_src hb
          (Or.inr (Or.inr (Or.inl ⟨x, c, d, a, b, rfl, rfl, hc, rfl, hd, hA, hB, rfl⟩)))
      rw [randomOracle_run_bind_of_some hB, randomOracle.run_eq (spec₀ := sha2ExtSpec vp), hA,
        randomOracle_run_bind_of_some hv, prefixBytes_sha2BlkVal, map_pure]
      exact Sha2StepDom.of_same fun _ _ => Iff.rfl
  | none =>
      have htl : E (.inr (.inr (.inl (x, c)))) = none := by
        rw [hA] at hbt
        simpa using hbt.symm
      have hbl₁ : ∀ b : Bytes (sha2Dl vp - sha2SliceLen vp c),
          (E.cacheQuery (.inr (.inr (.inl (x, c)))) b) (.inr (.inl (x, c))) = none := fun b => by
        rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
        exact hA
      let F : Bytes (sha2Dl vp) → Bytes (sha2SliceLen vp c) ×
          (Sha2SimState vp × (sha2ExtSpec vp).QueryCache) := fun u =>
        ((e u).1, (st, (E.cacheQuery (.inr (.inr (.inl (x, c)))) (e u).2).cacheQuery
          (.inr (.inl (x, c))) (e u).1))
      have hT : F <$> ($ᵗ (sha2RoleSpec vp).Range (sha2BlkRole vp x d c)) =ᵈ
          (((sha2ExtSpec vp).randomOracle (.inr (.inr (.inl (x, c))))).run E >>= fun b =>
            (fun z => (z.1, (st, z.2))) <$>
              ((sha2ExtSpec vp).randomOracle (.inr (.inl (x, c)))).run b.2) := by
        have hprog : (((sha2ExtSpec vp).randomOracle (.inr (.inr (.inl (x, c))))).run E >>=
            fun b => (fun z => (z.1, (st, z.2))) <$>
              ((sha2ExtSpec vp).randomOracle (.inr (.inl (x, c)))).run b.2) =
            F <$> (do
              let b ← $ᵗ Bytes (sha2Dl vp - sha2SliceLen vp c)
              let a ← $ᵗ Bytes (sha2SliceLen vp c)
              pure (e.symm (a, b))) := by
          rw [randomOracle_run_bind_of_none htl, map_bind]
          refine bind_congr fun b => ?_
          rw [randomOracle.run_eq, hbl₁ b, map_bind, map_bind]
          refine bind_congr fun a => ?_
          simp only [map_pure, F, Equiv.apply_symm_apply]
        rw [hprog]
        refine (EvalDistEq.map ?_ F).symm
        exact SampleableType.evalDistEq_uniformSample_pair_of_bijective
          (f := fun b a => e.symm (a, b))
          (e.symm.bijective.comp (Equiv.prodComm _ _).bijective)
      have hW : (fun y => (prefixBytes (sha2SliceLen vp c) y.1, y.2)) <$>
          ((sha2RoleSpec vp).randomOracle (sha2BlkRole vp x d c)).run (sha2View (st, E)) =ᵈ
          (((sha2RoleSpec vp).randomOracle (sha2BlkRole vp x d c)).run (sha2View (st, E)) >>=
            fun b => pure (prefixBytes (sha2SliceLen vp c) b.1, b.2)) := by
        rw [map_eq_bind_pure_comp]
        exact EvalDistEq.rfl
      refine Sha2StepDom.congr hT hW (Sha2StepDom.of_draw hb (j₀ := sha2BlkRole vp x d c)
        (fun u => (e u).1) (fun u => (F u).2) fun u j w => ?_)
      have h := sha2Src_blk_add (st := st) hc (e u).1 (e u).2 hA htl hd j w
      rwa [show sha2BlkVal vp (e u).1 (e u).2 = u from e.symm_apply_apply u] at h

/-- The signer's block step of the simulated world: the digest string, the rest, the part. -/
theorem sha2TImpl_run_sig_blk (x : Sha2HmsgIn vp) (c : ℕ) (hc : c < sha2MgfBlocks vp)
    (st : Sha2SimState vp) (E : (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp true (.inr (.inl (.blk x c hc)))).run (st, E) =
    ((sha2ExtSpec vp).randomOracle (.inl (sha2DigRole vp x))).run E >>= fun a =>
      ((sha2ExtSpec vp).randomOracle (.inr (.inr (.inl (x, c))))).run a.2 >>= fun b =>
        (fun z => (z.1, (st, z.2))) <$>
          ((sha2ExtSpec vp).randomOracle (.inr (.inl (x, c)))).run b.2 := by
  rw [sha2TImpl_run_sig]
  change _ <$> (simulateQ (sha2ExtSpec vp).romImpl ((extRole vp (sha2DigRole vp x) >>=
    fun _ => extTl vp (x, c) >>= fun _ => pure ()) >>= fun _ => extBl vp (x, c))).run E = _
  rw [bind_assoc, simulateQ_bind, StateT.run_bind, simulateQ_romImpl_extRole]
  refine (map_bind _ _ _).trans (bind_congr fun a => ?_)
  rw [bind_assoc, simulateQ_bind, StateT.run_bind]
  erw [simulateQ_romImpl_roQuery]
  refine (map_bind _ _ _).trans (bind_congr fun b => ?_)
  rw [pure_bind]
  erw [simulateQ_romImpl_roQuery]
  rfl

/-- **The signer's block step** is dominated. -/
theorem sha2StepDom_sig_blk (x : Sha2HmsgIn vp) (c : ℕ) (hc : c < sha2MgfBlocks vp)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) (hinv : Sha2Inv p) (hb : ¬sha2Bad p) :
    Sha2StepDom ((sha2TImpl vp true (.inr (.inl (.blk x c hc)))).run p)
      ((sha2W1SubImpl vp (.inr (.inl (.blk x c hc)))).run (sha2View p)) := by
  obtain ⟨st, E⟩ := p
  have hT := sha2TImpl_run_sig_blk x c hc st E
  have hW : (sha2W1SubImpl vp (.inr (.inl (.blk x c hc)))).run (sha2View (st, E)) =
      ((sha2RoleSpec vp).randomOracle (sha2DigRole vp x)).run (sha2View (st, E)) >>= fun a =>
        ((sha2RoleSpec vp).randomOracle (sha2BlkRole vp x a.1 c)).run a.2 >>= fun b =>
          pure (prefixBytes (sha2SliceLen vp c) b.1, b.2) := by
    change (simulateQ (sha2RoleSpec vp).romImpl (hmsgQuery vp x.1 x.2.1 (x.2.2.1.toList ++ x.2.2.2)
      >>= fun d => hmsgQuery vp x.1 x.2.1 (d.toList ++ mgfCounter c) >>= fun b =>
        pure (prefixBytes (sha2SliceLen vp c) b))).run _ = _
    rw [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_hmsgQuery]
    refine bind_congr fun a => ?_
    rw [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_hmsgQuery]
    refine bind_congr fun b => ?_
    rfl
  rw [hT, hW]
  cases hE : E (.inl (sha2DigRole vp x)) with
  | some d =>
      have hv : sha2View (st, E) (sha2DigRole vp x) = some d :=
        sha2View_apply_of_src hb (Or.inl hE)
      rw [randomOracle_run_bind_of_some hE]
      erw [randomOracle_run_bind_of_some hv]
      exact sha2StepDom_blk_of_dig x hc hb hE (hinv.blTl (x, c))
  | none =>
      rw [randomOracle_run_bind_of_none hE]
      refine Sha2StepDom.of_draw_bind hb (j₀ := sha2DigRole vp x)
        (fun u : (sha2RoleSpec vp).Range (sha2DigRole vp x) =>
          (st, E.cacheQuery (.inl (sha2DigRole vp x)) u))
        (fun u => sha2Src_role_add u rfl hinv hE) _ _ (fun u hbu z hz => ?_) (fun u hbu => ?_)
      · obtain ⟨b, hb₁, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
        erw [support_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact sha2Bad_mono (fun t v h => cache_mono_of_mem_support_randomOracle_run hw
          (cache_mono_of_mem_support_randomOracle_run hb₁ h)) hbu
      · refine sha2StepDom_blk_of_dig x hc hbu (QueryCache.cacheQuery_self _ _ _) ?_
        rw [QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_of_ne _ _ (by simp)]
        exact hinv.blTl (x, c)

end SLHDSA.Security
