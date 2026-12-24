/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import HashSig.SLHDSA.Security.Sha2ExtraGood

/-!
# The charge of the deferred extra queries

The extra queries of one signer query (`sha2ExtraRun`) leave the good states of the extra phase
(`Sha2ExtraGood`) with probability at most a weight that they add to the potential `sha2Pot`
(`sha2ExtraRun_charge`). Over the extra queries of a log, a state that is good ends in a state
whose sources disagree, with potential at most `K`, with probability at most `K` less the
starting potential (`prEvent_sha2Extras_bad_le`).

## Main definitions

* `sha2ExtraRun`: the extra queries of one signer query, under the lazy oracles.

## Main statements

* `sha2ExtraRun_charge`: the charge of the extra queries of one logged signer query.
* `prEvent_sha2Extras_bad_le`: the charge of the extra queries of a log.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.Security

open Concrete

/-! ## Charges of a step -/

section Generic

variable {β σ : Type} {G : σ → Prop} {Φ : σ → ℝ≥0∞} {φ : ℝ≥0∞}

/-- A charge of `0`: every outcome is good, and the potential does not drop. -/
theorem exists_charge_of_forall {mx : ProbComp (β × σ)} (hg : ∀ z ∈ support mx, G z.2)
    (hmono : ∀ z ∈ support mx, φ ≤ Φ z.2) :
    ∃ w : ℝ≥0∞, Pr{let z ← mx}[¬G z.2] ≤ w ∧ ∀ z ∈ support mx, w + φ ≤ Φ z.2 := by
  refine ⟨0, ?_, fun z hz => by rw [zero_add]; exact hmono z hz⟩
  refine (prEvent_mono_of_support _ _ (fun _ => False) fun z hz h => h (hg z hz)).trans ?_
  rw [prEvent_false]

/-- A charge of a draw: the step draws `u` uniformly and lands on `F u`; off a set of `u` of
probability at most `w`, the outcome is good, and every outcome adds `w` to the potential. -/
theorem exists_charge_of_draw {T : Type} [SampleableType T] {mx : ProbComp (β × σ)}
    (F : T → β × σ) (hmx : mx = F <$> ($ᵗ T : ProbComp T)) (B : T → Prop) (w : ℝ≥0∞)
    (hg : ∀ u, ¬B u → G (F u).2) (hB : Pr{let u ← $ᵗ T}[B u] ≤ w)
    (hpot : ∀ u, w + φ ≤ Φ (F u).2) :
    ∃ w' : ℝ≥0∞, Pr{let z ← mx}[¬G z.2] ≤ w' ∧ ∀ z ∈ support mx, w' + φ ≤ Φ z.2 := by
  subst hmx
  refine ⟨w, ?_, fun z hz => ?_⟩
  · rw [prEvent_map]
    exact (prEvent_mono_of_support _ _ B fun u _ h => by_contra fun hB' => h (hg u hB')).trans hB
  · rw [support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hpot u

/-- A charged step followed by a step that keeps good states and does not lower the potential is
charged with the same weight. -/
theorem exists_charge_bind {γ : Type} {mx : ProbComp (β × σ)} {f : β × σ → ProbComp (γ × σ)}
    (h : ∃ w : ℝ≥0∞, Pr{let z ← mx}[¬G z.2] ≤ w ∧ ∀ z ∈ support mx, w + φ ≤ Φ z.2)
    (hf : ∀ z ∈ support mx, G z.2 → ∀ y ∈ support (f z), G y.2)
    (hmono : ∀ z ∈ support mx, ∀ y ∈ support (f z), Φ z.2 ≤ Φ y.2) :
    ∃ w : ℝ≥0∞, Pr{let y ← mx >>= f}[¬G y.2] ≤ w ∧ ∀ y ∈ support (mx >>= f), w + φ ≤ Φ y.2 := by
  obtain ⟨w, hw, hΦ⟩ := h
  refine ⟨w, ?_, fun y hy => ?_⟩
  · refine (prEvent_bind_le_add_of_not_bad mx f (fun z => ¬G z.2) _ 0 fun z hz hz' => ?_).trans
      (by rw [add_zero]; exact hw)
    exact (prEvent_mono_of_support _ _ (fun _ => False)
      fun y hy hy' => hy' (hf z hz (not_not.1 hz') y hy)).trans (le_of_eq (prEvent_false _))
  · obtain ⟨z, hz, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
    exact (hΦ z hz).trans (hmono z hz y hy)

/-- **A charged step followed by a charged continuation**: from a start of potential `φ`, a step
that leaves the good states with probability at most `w` and adds `w` to the potential, followed
by a continuation that from good states fires `Q` with `Ψ ≤ K` with probability at most `K` less
the potential, fires `Q` with `Ψ ≤ K` with probability at most `K - φ`. -/
theorem prEvent_bind_and_le_of_step {mx : ProbComp (β × σ)} {τ : Type}
    {f : β × σ → ProbComp τ} {Q : τ → Prop} {Ψ : τ → ℝ≥0∞} {K w : ℝ≥0∞} (hK : K ≠ ⊤)
    (hw : Pr{let z ← mx}[¬G z.2] ≤ w) (hΦ : ∀ z ∈ support mx, w + φ ≤ Φ z.2)
    (hmono : ∀ z ∈ support mx, ∀ y ∈ support (f z), Φ z.2 ≤ Ψ y)
    (hf : ∀ z ∈ support mx, G z.2 → Pr{let y ← f z}[Q y ∧ Ψ y ≤ K] ≤ K - Φ z.2) :
    Pr{let y ← mx >>= f}[Q y ∧ Ψ y ≤ K] ≤ K - φ := by
  by_cases hK' : w + φ ≤ K
  · refine (prEvent_bind_le_add_of_not_bad mx f (fun z => ¬G z.2) _ (K - (w + φ))
      fun z hz hz' => ?_).trans ?_
    · exact (hf z hz (not_not.1 hz')).trans (tsub_le_tsub_left (hΦ z hz) K)
    · calc _ ≤ w + (K - (w + φ)) := by gcongr
        _ = K - φ := by
          rw [tsub_add_eq_tsub_tsub_swap, add_tsub_cancel_of_le (ENNReal.le_sub_of_add_le_right
            (ne_top_of_le_ne_top hK (le_add_self.trans hK')) hK')]
  · refine (le_of_le_of_eq (prEvent_mono_of_support _ _ (fun _ => False)
      fun y hy hQ => hK' ?_) (prEvent_false _)).trans zero_le
    obtain ⟨z, hz, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
    exact ((hΦ z hz).trans (hmono z hz y hy)).trans hQ.2

/-- A charge is kept when the step's answer is mapped. -/
theorem exists_charge_map_fst {γ : Type} {mx : ProbComp (β × σ)} (g : β → γ)
    (h : ∃ w : ℝ≥0∞, Pr{let z ← mx}[¬G z.2] ≤ w ∧ ∀ z ∈ support mx, w + φ ≤ Φ z.2) :
    ∃ w : ℝ≥0∞, Pr{let z ← (fun y => (g y.1, y.2)) <$> mx}[¬G z.2] ≤ w ∧
      ∀ z ∈ support ((fun y => (g y.1, y.2)) <$> mx), w + φ ≤ Φ z.2 := by
  obtain ⟨w, hw, hΦ⟩ := h
  refine ⟨w, by rw [prEvent_map]; exact hw, fun z hz => ?_⟩
  rw [support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact hΦ y hy

end Generic

variable {vp : ValidatedParams} {ρ : Bytes vp.params.n} {st : Sha2SimState vp}
  {E : (sha2ExtSpec vp).QueryCache} {l₀ : List (Sha2SigQuery vp)}

/-- A run under the lazy oracles only adds to the cache. -/
theorem le_snd_of_mem_support_romImpl_run {α : Type} {oa : OracleComp (unifSpec + sha2ExtSpec vp) α}
    {z : α × (sha2ExtSpec vp).QueryCache}
    (hz : z ∈ support ((simulateQ (sha2ExtSpec vp).romImpl oa).run E)) : E ≤ z.2 :=
  (OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching (z := z)
    uniformSampleImpl _ hz :)

/-! ## The charge of one draw -/

/-- **A digest drawn at an `hmsg` string beginning with the root** is charged: a fresh digest
leaves the good states only by meeting one of at most `2 · sha2Cnt` digests or by beginning with
the root. -/
theorem sha2ExtraCharge_hmsg (hS : Sha2Shape vp) (hg : Sha2ExtraGood vp ρ l₀ (st, E))
    {r s : Bytes vp.params.n} {rest : List Byte} (hρ : rest.take vp.params.n = ρ.toList) :
    ∃ w : ℝ≥0∞, Pr{let z ← ((sha2ExtSpec vp).randomOracle (.inl (.hmsg r s rest))).run E}[
        ¬Sha2ExtraGood vp ρ l₀ (st, z.2)] ≤ w ∧
      ∀ z ∈ support (((sha2ExtSpec vp).randomOracle (.inl (.hmsg r s rest))).run E),
        w + sha2Pot E ≤ sha2Pot z.2 := by
  cases h₀ : E (.inl (.hmsg r s rest)) with
  | some v =>
      rw [randomOracle_run_of_some h₀]
      refine exists_charge_of_forall (G := fun E' => Sha2ExtraGood vp ρ l₀ (st, E'))
        (Φ := sha2Pot) (fun z hz => ?_) (fun z hz => ?_) <;>
        rw [(mem_support_pure_iff _ _).1 hz]
      exact hg
  | none =>
      refine exists_charge_of_draw (G := fun E' => Sha2ExtraGood vp ρ l₀ (st, E'))
        (T := (sha2ExtSpec vp).Range (.inl (.hmsg r s rest)))
        (fun u => (u, E.cacheQuery (.inl (.hmsg r s rest)) u))
        (by rw [randomOracle_run_of_none h₀])
        (fun u => (∃ rest', vp.params.n ≤ rest'.length ∧ E (.inl (.hmsg r s rest')) = some u) ∨
            (∃ c < sha2MgfBlocks vp, (E (.inl (.hmsg r s (u.toList ++ mgfCounter c)))).isSome) ∨
            (∃ c < sha2MgfBlocks vp, rest = u.toList ++ mgfCounter c) ∨
            u.toList.take vp.params.n = ρ.toList)
        (sha2HmsgWeight E) (fun u hu => sha2ExtraGood_dig_fresh hS hg hρ h₀ u hu) ?_
        (fun u => sha2Pot_cacheQuery_hmsg u h₀)
      refine (prEvent_mono_of_support _ _ (fun u =>
        u ∈ sha2RoleVal E '' sha2CntSet E ∨ u ∈ sha2RolePre '' sha2CntSet E ∨
          u = bytesOfList (sha2Dl vp) rest ∨ u.toList.take vp.params.n = ρ.toList)
        fun u _ hu => ?_).trans ?_
      · rcases hu with ⟨rest', -, h⟩ | ⟨c, -, h⟩ | ⟨c, -, h⟩ | h
        · have hm' : Sha2Role.hmsg r s rest' ∈ sha2CntSet E := ⟨trivial, by rw [h]; rfl⟩
          refine Or.inl ⟨_, hm', ?_⟩
          change ((E (.inl (.hmsg r s rest')) : Option (Bytes (sha2Dl vp)))).getD _ = u
          rw [h]
          rfl
        · have hm' : Sha2Role.hmsg r s (u.toList ++ mgfCounter c) ∈ sha2CntSet E := ⟨trivial, h⟩
          refine Or.inr (Or.inl ⟨_, hm', ?_⟩)
          change bytesOfList (sha2Dl vp) (u.toList ++ mgfCounter c) = u
          rw [bytesOfList_append_of_length_eq (by simp), bytesOfList_toList]
        · refine Or.inr (Or.inr (Or.inl ?_))
          rw [h, bytesOfList_append_of_length_eq (by simp), bytesOfList_toList]
        · exact Or.inr (Or.inr (Or.inr h))
      · refine (prEvent_mono_of_support _ _ (fun u => (u ∈ sha2RoleVal E '' sha2CntSet E ∨
            u ∈ sha2RolePre '' sha2CntSet E ∨ u = bytesOfList (sha2Dl vp) rest) ∨
            u.toList.take vp.params.n = ρ.toList) fun u _ hu => by tauto).trans
          ((prEvent_or_le _ _ _).trans ?_)
        unfold sha2HmsgWeight
        gcongr
        · refine (prEvent_uniformSample_mem_image_union_le (sha2CntSet E) (sha2RoleVal E)
            sha2RolePre (bytesOfList (sha2Dl vp) rest) _ fun u hu => hu).trans (le_of_eq ?_)
          simp [sha2Cnt, div_eq_mul_inv]
        · exact prEvent_uniformSample_take_eq_le ρ

/-- **An inner digest drawn** is charged: a fresh digest leaves the good states only by meeting
one of at most `2 · sha2Cnt` digests. -/
theorem sha2ExtraCharge_inner (hg : Sha2ExtraGood vp ρ l₀ (st, E)) (k o : Bytes vp.params.n)
    (msg : List Byte) :
    ∃ w : ℝ≥0∞, Pr{let z ← ((sha2ExtSpec vp).randomOracle (.inl (.inner k o msg))).run E}[
        ¬Sha2ExtraGood vp ρ l₀ (st, z.2)] ≤ w ∧
      ∀ z ∈ support (((sha2ExtSpec vp).randomOracle (.inl (.inner k o msg))).run E),
        w + sha2Pot E ≤ sha2Pot z.2 := by
  cases h₀ : E (.inl (.inner k o msg)) with
  | some v =>
      rw [randomOracle_run_of_some h₀]
      refine exists_charge_of_forall (G := fun E' => Sha2ExtraGood vp ρ l₀ (st, E'))
        (Φ := sha2Pot) (fun z hz => ?_) (fun z hz => ?_) <;>
        rw [(mem_support_pure_iff _ _).1 hz]
      exact hg
  | none =>
      refine exists_charge_of_draw (G := fun E' => Sha2ExtraGood vp ρ l₀ (st, E'))
        (T := (sha2ExtSpec vp).Range (.inl (.inner k o msg)))
        (fun u => (u, E.cacheQuery (.inl (.inner k o msg)) u))
        (by rw [randomOracle_run_of_none h₀])
        (fun u => (∃ o' msg', E (.inl (.inner k o' msg')) = some u) ∨
          (E (.inl (.outer k u))).isSome) (sha2InnerWeight E) (fun u hu => ?_) ?_
        (fun u => sha2Pot_cacheQuery_of_counted (j₀ := .inner k o msg) u trivial id h₀)
      · exact sha2ExtraGood_inner_fresh hg h₀ u (fun o' msg' h => hu (Or.inl ⟨o', msg', h⟩))
          (Option.not_isSome_iff_eq_none.1 fun h => hu (Or.inr h))
      · refine (prEvent_uniformSample_mem_image_union_le (sha2CntSet E) (sha2RoleVal E)
          (sha2RoleVal E) (Vector.replicate _ 0) _ fun u hu => ?_).trans (le_of_eq ?_)
        · rcases hu with ⟨o', msg', h⟩ | h
          · have hm : Sha2Role.inner k o' msg' ∈ sha2CntSet E :=
              ⟨trivial, by rw [h]; rfl⟩
            refine Or.inl ⟨_, hm, ?_⟩
            change ((E (.inl (.inner k o' msg')) : Option (Bytes (sha2Dl vp)))).getD _ = u
            rw [h]
            rfl
          · have hm : Sha2Role.outer k u ∈ sha2CntSet E := ⟨trivial, h⟩
            exact Or.inl ⟨_, hm, rfl⟩
        · simp [sha2InnerWeight, sha2Cnt, div_eq_mul_inv]

/-! ## The charge of the extra queries -/

variable (vp) in
/-- The extra queries of one signer query, under the lazy oracles. -/
@[expose] noncomputable def sha2ExtraRun (q : Sha2SigQuery vp)
    (E : (sha2ExtSpec vp).QueryCache) : ProbComp (Unit × (sha2ExtSpec vp).QueryCache) :=
  (simulateQ (sha2ExtSpec vp).romImpl (sha2SigExtra vp q)).run E

/-- The digest string of an input under the root `ρ` begins with `ρ`. -/
theorem take_sha2DigRole_rest {x : Sha2HmsgIn vp} (hx : x.2.2.1 = ρ) :
    (x.2.2.1.toList ++ x.2.2.2).take vp.params.n = ρ.toList := by
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), hx]

/-- **The extra queries of a logged signer query are charged.** -/
theorem sha2ExtraRun_charge (hS : Sha2Shape vp) (hg : Sha2ExtraGood vp ρ l₀ (st, E))
    {q : Sha2SigQuery vp} (hq : q ∈ l₀) :
    ∃ w : ℝ≥0∞, Pr{let z ← sha2ExtraRun vp q E}[¬Sha2ExtraGood vp ρ l₀ (st, z.2)] ≤ w ∧
      ∀ z ∈ support (sha2ExtraRun vp q E), w + sha2Pot E ≤ sha2Pot z.2 := by
  cases q with
  | thash s' k xs =>
      have h : sha2ExtraRun vp (.thash s' k xs) E = pure ((), E) := by
        change (simulateQ (sha2ExtSpec vp).romImpl (pure () :
          OracleComp (unifSpec + sha2ExtSpec vp) Unit)).run E = _
        rw [simulateQ_pure, StateT.run_pure]
      rw [h]
      refine exists_charge_of_forall (G := fun E' => Sha2ExtraGood vp ρ l₀ (st, E'))
        (Φ := sha2Pot) (fun z hz => ?_) (fun z hz => ?_) <;>
        rw [(mem_support_pure_iff _ _).1 hz]
      exact hg
  | dig x =>
      have h : sha2ExtraRun vp (.dig x) E = (fun y => ((), y.2)) <$>
          ((sha2ExtSpec vp).randomOracle (.inl (sha2DigRole vp x))).run E := by
        change (simulateQ (sha2ExtSpec vp).romImpl (extRole vp (sha2DigRole vp x) >>=
          fun _ => pure ())).run E = _
        rw [run_simulateQ_bind_pure_unit, simulateQ_romImpl_extRole]
        rfl
      rw [h]
      exact exists_charge_map_fst
        (G := fun E' => Sha2ExtraGood vp ρ l₀ (st, E')) (Φ := sha2Pot) (fun _ => ())
        (sha2ExtraCharge_hmsg hS hg (r := x.1) (s := x.2.1) (take_sha2DigRole_rest (hg.log _ hq)))
  | inner y =>
      have h : sha2ExtraRun vp (.inner y) E = (fun y => ((), y.2)) <$>
          ((sha2ExtSpec vp).randomOracle (.inl (.inner y.skPrf y.optRand y.msg))).run E := by
        change (simulateQ (sha2ExtSpec vp).romImpl (extRole vp (.inner y.skPrf y.optRand y.msg)
          >>= fun _ => pure ())).run E = _
        rw [run_simulateQ_bind_pure_unit, simulateQ_romImpl_extRole]
        rfl
      rw [h]
      exact exists_charge_map_fst
        (G := fun E' => Sha2ExtraGood vp ρ l₀ (st, E')) (Φ := sha2Pot) (fun _ => ())
        (sha2ExtraCharge_inner hg y.skPrf y.optRand y.msg)
  | outer y =>
      have h : sha2ExtraRun vp (.outer y) E = (fun y => ((), y.2)) <$>
          ((sha2ExtSpec vp).randomOracle (.inl (.inner y.skPrf y.optRand y.msg))).run E := by
        change (simulateQ (sha2ExtSpec vp).romImpl (extRole vp (.inner y.skPrf y.optRand y.msg)
          >>= fun _ => pure ())).run E = _
        rw [run_simulateQ_bind_pure_unit, simulateQ_romImpl_extRole]
        rfl
      rw [h]
      exact exists_charge_map_fst
        (G := fun E' => Sha2ExtraGood vp ρ l₀ (st, E')) (Φ := sha2Pot) (fun _ => ())
        (sha2ExtraCharge_inner hg y.skPrf y.optRand y.msg)
  | blk x c hc =>
      have h : sha2ExtraRun vp (.blk x c hc) E =
          ((sha2ExtSpec vp).randomOracle (.inl (sha2DigRole vp x))).run E >>= fun a =>
            (fun b => ((), b.2)) <$>
              ((sha2ExtSpec vp).randomOracle (.inr (.inr (.inl (x, c))))).run a.2 := by
        change (simulateQ (sha2ExtSpec vp).romImpl (extRole vp (sha2DigRole vp x) >>=
          fun _ => extTl vp (x, c) >>= fun _ => pure ())).run E = _
        rw [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_extRole]
        refine bind_congr fun a => ?_
        rw [run_simulateQ_bind_pure_unit]
        erw [simulateQ_romImpl_roQuery]
        rfl
      rw [h]
      refine exists_charge_bind
        (G := fun E' => Sha2ExtraGood vp ρ l₀ (st, E')) (Φ := sha2Pot)
        (sha2ExtraCharge_hmsg hS hg (r := x.1) (s := x.2.1)
          (take_sha2DigRole_rest (hg.log _ hq).1))
        (fun z hz hz' y hy => ?_) (fun z hz y hy => sha2Pot_mono ?_)
      · have hd : z.2 (.inl (sha2DigRole vp x)) = some z.1 := by
          rcases mem_support_randomOracle_run_cases hz with ⟨h₁, h₂⟩ | ⟨-, h₂⟩
          · rw [h₂]
            exact h₁
          · rw [h₂]
            exact QueryCache.cacheQuery_self _ _ _
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hz'.log _ hq).2
        rw [support_map] at hy
        obtain ⟨b, hb, rfl⟩ := hy
        rcases mem_support_randomOracle_run_cases hb with ⟨-, h₂⟩ | ⟨h₁, h₂⟩
        · change Sha2ExtraGood vp ρ l₀ (st, b.2)
          rw [h₂]
          exact hz'
        · change Sha2ExtraGood vp ρ l₀ (st, b.2)
          rw [h₂]
          exact sha2ExtraGood_tl hS hz' hc ha hd h₁ _
      · rw [support_map] at hy
        obtain ⟨b, hb, rfl⟩ := hy
        rcases mem_support_randomOracle_run_cases hb with ⟨-, h₂⟩ | ⟨h₁, h₂⟩
        · rw [h₂]
        · rw [h₂]
          exact QueryCache.le_cacheQuery _ h₁

/-- **The charge of the extra queries of a log.** From a good state of the extra queries whose
log holds the queries of `l`, the extra queries of `l` end in a state whose sources disagree,
with potential at most `K`, with probability at most `K` less the starting potential. -/
theorem prEvent_sha2Extras_bad_le (hS : Sha2Shape vp) {K : ℝ≥0∞} (hK : K ≠ ⊤) :
    ∀ (l : List (Sha2SigQuery vp)), (∀ q ∈ l, q ∈ l₀) → ∀ E : (sha2ExtSpec vp).QueryCache,
      Sha2ExtraGood vp ρ l₀ (st, E) →
      Pr{let z ← (simulateQ (sha2ExtSpec vp).romImpl (sha2Extras vp l)).run E}[
        sha2Bad (st, z.2) ∧ sha2Pot z.2 ≤ K] ≤ K - sha2Pot E := by
  intro l
  induction l with
  | nil =>
      intro _ E hg
      change Pr{let z ← (simulateQ (sha2ExtSpec vp).romImpl (pure () :
        OracleComp (unifSpec + sha2ExtSpec vp) Unit)).run E}[_] ≤ _
      rw [simulateQ_pure, StateT.run_pure]
      refine (prEvent_mono_of_support _ _ (fun _ => False) fun z hz h => hg.bad ?_).trans
        (by rw [prEvent_false]; exact zero_le)
      rw [(mem_support_pure_iff _ _).1 hz] at h
      exact h.1
  | cons q l ih =>
      intro hl E hg
      change Pr{let z ← (simulateQ (sha2ExtSpec vp).romImpl (sha2SigExtra vp q >>= fun _ =>
        sha2Extras vp l)).run E}[_] ≤ _
      rw [simulateQ_bind, StateT.run_bind]
      obtain ⟨w, hw, hΦ⟩ := sha2ExtraRun_charge hS hg (hl q List.mem_cons_self)
      exact prEvent_bind_and_le_of_step (G := fun E' => Sha2ExtraGood vp ρ l₀ (st, E'))
        (Φ := sha2Pot) hK hw hΦ
        (fun z _ y hy => sha2Pot_mono (le_snd_of_mem_support_romImpl_run hy))
        (fun z _ hz => ih (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) z.2 hz)

end SLHDSA.Security
