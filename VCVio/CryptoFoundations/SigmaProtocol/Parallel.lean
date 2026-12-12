/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Hall
-/

module

public import VCVio.CryptoFoundations.SigmaProtocol.ChallengeRestriction
public import VCVio.EvalDist.Monad.Branch
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.Measure
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Products and parallel repetition of Σ-protocols

Constructions on protocols for a fixed statement type and relation, in any participants' monad:

* `ChallengeVerifyProtocol.unit`: one-point commitment, state, challenge and response spaces; the
  verifier accepts everything.
* `ChallengeVerifyProtocol.prod σ₁ σ₂`: `σ₁` and `σ₂` side by side on the same statement and
  witness, with a pair of challenges; the verifier accepts when both halves accept.
* `ChallengeVerifyProtocol.map σ eC eP eCh eR`: `σ` with its commitment, prover-state, challenge
  and response types transported along equivalences.
* `ChallengeVerifyProtocol.parallel σ t`: `t` copies of `σ`, with every message indexed by
  `Fin t`, built from the three above by recursion on `t` along `Fin.consEquiv`.

`SigmaProtocol.unit`, `SigmaProtocol.prod`, `SigmaProtocol.map` and `SigmaProtocol.parallel` add
the commitment simulator and the extractor. The extractor of a product runs the extractor of a
half in which the two challenges differ.

## Main statements

At `m := ProbComp`, each construction preserves perfect completeness, unique responses, special
soundness and perfect HVZK, with simulators `unitTranscript`, `prodTranscript`, `mapTranscript`
and `parallelTranscript`. Commitment predictability bounds multiply under `prod`, so `t` copies
of a protocol with predictability `β` have predictability `β ^ t`
(`ChallengeVerifyProtocol.simCommitPredictability_parallel`), while the challenge space
`Fin t → Chal` has `|Chal| ^ t` elements. These are the two quantities in the Fiat-Shamir
bound.

`perfectlyComplete_iff_forall_verify` restates perfect completeness at `m := ProbComp` through
supports: every honest commitment and every honest response to every challenge verify.
-/

public section

universe u

open OracleSpec OracleComp
open scoped ENNReal

variable {m : Type → Type u} {Stmt Wit : Type} {rel : Stmt → Wit → Bool}

namespace ChallengeVerifyProtocol

/-! ## The constructions -/

section defs

variable {C P Ch R C₁ P₁ Ch₁ R₁ C₂ P₂ Ch₂ R₂ C' P' Ch' R' : Type}

/-- The trivial protocol: one-point commitment, state, challenge and response spaces, and a
verifier that accepts everything. It is the zero-copy case of `parallel`. -/
@[expose]
def unit [Pure m] : ChallengeVerifyProtocol m Stmt Wit Unit Unit Unit Unit rel where
  commit _ _ := pure ((), ())
  respond _ _ _ _ := pure ()
  verify _ _ _ _ := true

/-- `σ₁` and `σ₂` side by side on the same statement and witness. The challenge is a pair, one
half answered by each protocol, and the verifier accepts when both halves accept. -/
@[expose]
def prod [Monad m] (σ₁ : ChallengeVerifyProtocol m Stmt Wit C₁ P₁ Ch₁ R₁ rel)
    (σ₂ : ChallengeVerifyProtocol m Stmt Wit C₂ P₂ Ch₂ R₂ rel) :
    ChallengeVerifyProtocol m Stmt Wit (C₁ × C₂) (P₁ × P₂) (Ch₁ × Ch₂) (R₁ × R₂) rel where
  commit x w := do
    let a ← σ₁.commit x w
    let b ← σ₂.commit x w
    pure ((a.1, b.1), (a.2, b.2))
  respond x w s c := do
    let r ← σ₁.respond x w s.1 c.1
    let q ← σ₂.respond x w s.2 c.2
    pure (r, q)
  verify x y c r := σ₁.verify x y.1 c.1 r.1 && σ₂.verify x y.2 c.2 r.2

/-- `σ` with its commitment, prover-state, challenge and response types transported along
equivalences. The new prover and verifier translate back, run `σ`, and translate forward. -/
@[expose]
def map [Functor m] (σ : ChallengeVerifyProtocol m Stmt Wit C P Ch R rel)
    (eC : C ≃ C') (eP : P ≃ P') (eCh : Ch ≃ Ch') (eR : R ≃ R') :
    ChallengeVerifyProtocol m Stmt Wit C' P' Ch' R' rel where
  commit x w := (fun p => (eC p.1, eP p.2)) <$> σ.commit x w
  respond x w s c := eR <$> σ.respond x w (eP.symm s) (eCh.symm c)
  verify x y c r := σ.verify x (eC.symm y) (eCh.symm c) (eR.symm r)

/-- `t` copies of `σ` on the same statement and witness, with commitments, prover states,
challenges and responses indexed by `Fin t`; the verifier accepts when every copy accepts.
Zero copies is `unit`, and `t + 1` copies are `σ` beside `t` copies, transported along
`Fin.consEquiv`. -/
@[expose]
def parallel [Monad m] (σ : ChallengeVerifyProtocol m Stmt Wit C P Ch R rel) :
    (t : ℕ) →
      ChallengeVerifyProtocol m Stmt Wit (Fin t → C) (Fin t → P) (Fin t → Ch) (Fin t → R) rel
  | 0 => unit.map (Equiv.ofUnique _ _) (Equiv.ofUnique _ _) (Equiv.ofUnique _ _)
      (Equiv.ofUnique _ _)
  | t + 1 => (σ.prod (σ.parallel t)).map (Fin.consEquiv fun _ => C)
      (Fin.consEquiv fun _ => P) (Fin.consEquiv fun _ => Ch) (Fin.consEquiv fun _ => R)

/-- The transcript simulator of `unit`. -/
@[expose]
def unitTranscript [Pure m] (_x : Stmt) : m (Unit × Unit × Unit) := pure ((), (), ())

/-- The transcript simulator of `prod`: run both simulators and pair the results. -/
@[expose]
def prodTranscript [Monad m] (S₁ : Stmt → m (C₁ × Ch₁ × R₁)) (S₂ : Stmt → m (C₂ × Ch₂ × R₂))
    (x : Stmt) : m ((C₁ × C₂) × (Ch₁ × Ch₂) × (R₁ × R₂)) := do
  let t₁ ← S₁ x
  let t₂ ← S₂ x
  pure ((t₁.1, t₂.1), (t₁.2.1, t₂.2.1), (t₁.2.2, t₂.2.2))

/-- The transcript simulator of `map`: the simulator of `σ`, transported. -/
@[expose]
def mapTranscript [Functor m] (eC : C ≃ C') (eCh : Ch ≃ Ch') (eR : R ≃ R')
    (S : Stmt → m (C × Ch × R)) (x : Stmt) : m (C' × Ch' × R') :=
  (fun t => (eC t.1, eCh t.2.1, eR t.2.2)) <$> S x

/-- The transcript simulator of `parallel σ t`, built from a simulator `S` of `σ`: `t` runs
of `S`. -/
@[expose]
def parallelTranscript [Monad m] (S : Stmt → m (C × Ch × R)) :
    (t : ℕ) → Stmt → m ((Fin t → C) × (Fin t → Ch) × (Fin t → R))
  | 0 => mapTranscript (Equiv.ofUnique _ _) (Equiv.ofUnique _ _) (Equiv.ofUnique _ _)
      unitTranscript
  | t + 1 => mapTranscript (Fin.consEquiv fun _ => C) (Fin.consEquiv fun _ => Ch)
      (Fin.consEquiv fun _ => R) (prodTranscript S (parallelTranscript S t))

end defs

/-! ## Unique responses -/

section uniqueResponses

variable {C P Ch R C₁ P₁ Ch₁ R₁ C₂ P₂ Ch₂ R₂ C' P' Ch' R' : Type}

/-- The trivial protocol has unique responses: its response space has one element. -/
theorem uniqueResponses_unit [Pure m] :
    (unit : ChallengeVerifyProtocol m Stmt Wit Unit Unit Unit Unit rel).UniqueResponses :=
  fun _ _ _ _ _ _ _ => rfl

/-- Side-by-side composition preserves unique responses, half by half. -/
theorem UniqueResponses.prod [Monad m] {σ₁ : ChallengeVerifyProtocol m Stmt Wit C₁ P₁ Ch₁ R₁ rel}
    {σ₂ : ChallengeVerifyProtocol m Stmt Wit C₂ P₂ Ch₂ R₂ rel}
    (h₁ : σ₁.UniqueResponses) (h₂ : σ₂.UniqueResponses) : (σ₁.prod σ₂).UniqueResponses := by
  intro x pc ω p₁ p₂ hv₁ hv₂
  simp only [ChallengeVerifyProtocol.prod, Bool.and_eq_true] at hv₁ hv₂
  exact Prod.ext (h₁ x pc.1 ω.1 p₁.1 p₂.1 hv₁.1 hv₂.1) (h₂ x pc.2 ω.2 p₁.2 p₂.2 hv₁.2 hv₂.2)

/-- Transport along equivalences preserves unique responses. -/
theorem UniqueResponses.map [Functor m] {σ : ChallengeVerifyProtocol m Stmt Wit C P Ch R rel}
    (h : σ.UniqueResponses) (eC : C ≃ C') (eP : P ≃ P') (eCh : Ch ≃ Ch') (eR : R ≃ R') :
    (σ.map eC eP eCh eR).UniqueResponses :=
  fun x _ _ _ _ hv₁ hv₂ => eR.symm.injective (h x _ _ _ _ hv₁ hv₂)

/-- `t` copies of a protocol with unique responses have unique responses. -/
theorem UniqueResponses.parallel [Monad m] {σ : ChallengeVerifyProtocol m Stmt Wit C P Ch R rel}
    (h : σ.UniqueResponses) (t : ℕ) : (σ.parallel t).UniqueResponses := by
  induction t with
  | zero => exact uniqueResponses_unit.map _ _ _ _
  | succ t ih => exact (h.prod ih).map _ _ _ _

end uniqueResponses

/-! ## Perfect completeness -/

section completeness

variable {C P Ch R C₁ P₁ Ch₁ R₁ C₂ P₂ Ch₂ R₂ C' P' Ch' R' : Type}

/-- Perfect completeness at `m := ProbComp`, through supports: for every valid pair `(x, w)`,
every honest commitment and every honest response to every challenge verify. -/
theorem perfectlyComplete_iff_forall_verify
    (σ : ChallengeVerifyProtocol ProbComp Stmt Wit C P Ch R rel) :
    σ.PerfectlyComplete ↔ ∀ x w, rel x w = true → ∀ ω, ∀ pc sc,
      (pc, sc) ∈ support (σ.commit x w) → ∀ π ∈ support (σ.respond x w sc ω),
        σ.verify x pc ω π = true := by
  refine ⟨fun H x w hw ω pc sc hp π hπ =>
    PerfectlyComplete.verify H x w hw pc sc hp ω π hπ, fun H x w hw ω => ?_⟩
  apply (evalDist_apply_setOf_eq_one_iff_forall_mem_support _ (· = true)).mpr
  intro b hb
  simp only [mem_support_bind_iff, mem_support_pure_iff] at hb
  obtain ⟨⟨pc, sc⟩, hp, π, hπ, rfl⟩ := hb
  exact H x w hw ω pc sc hp π hπ

/-- The trivial protocol is perfectly complete: its verifier accepts everything. -/
theorem perfectlyComplete_unit :
    (unit : ChallengeVerifyProtocol ProbComp Stmt Wit Unit Unit Unit Unit rel).PerfectlyComplete :=
  (perfectlyComplete_iff_forall_verify _).mpr fun _ _ _ _ _ _ _ _ _ => rfl

/-- Side-by-side composition preserves perfect completeness: each half of an honest transcript
verifies. -/
theorem PerfectlyComplete.prod {σ₁ : ChallengeVerifyProtocol ProbComp Stmt Wit C₁ P₁ Ch₁ R₁ rel}
    {σ₂ : ChallengeVerifyProtocol ProbComp Stmt Wit C₂ P₂ Ch₂ R₂ rel}
    (h₁ : σ₁.PerfectlyComplete) (h₂ : σ₂.PerfectlyComplete) : (σ₁.prod σ₂).PerfectlyComplete := by
  rw [perfectlyComplete_iff_forall_verify] at h₁ h₂ ⊢
  intro x w hw ω pc sc hp π hπ
  simp only [ChallengeVerifyProtocol.prod, mem_support_bind_iff, mem_support_pure_iff,
    Prod.mk.injEq] at hp hπ
  obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hp
  obtain ⟨r, hr, q, hq, rfl⟩ := hπ
  simp only [ChallengeVerifyProtocol.prod, Bool.and_eq_true]
  exact ⟨h₁ x w hw ω.1 a.1 a.2 ha r hr, h₂ x w hw ω.2 b.1 b.2 hb q hq⟩

/-- Transport along equivalences preserves perfect completeness. -/
theorem PerfectlyComplete.map {σ : ChallengeVerifyProtocol ProbComp Stmt Wit C P Ch R rel}
    (h : σ.PerfectlyComplete) (eC : C ≃ C') (eP : P ≃ P') (eCh : Ch ≃ Ch') (eR : R ≃ R') :
    (σ.map eC eP eCh eR).PerfectlyComplete := by
  rw [perfectlyComplete_iff_forall_verify] at h ⊢
  intro x w hw ω pc sc hp π hπ
  simp only [ChallengeVerifyProtocol.map, support_map, Set.mem_image, Prod.mk.injEq] at hp hπ
  obtain ⟨p, hp, rfl, rfl⟩ := hp
  obtain ⟨r, hr, rfl⟩ := hπ
  simp only [ChallengeVerifyProtocol.map, Equiv.symm_apply_apply] at hr ⊢
  exact h x w hw _ p.1 p.2 hp r hr

/-- `t` copies of a perfectly complete protocol are perfectly complete. -/
theorem PerfectlyComplete.parallel {σ : ChallengeVerifyProtocol ProbComp Stmt Wit C P Ch R rel}
    (h : σ.PerfectlyComplete) (t : ℕ) : (σ.parallel t).PerfectlyComplete := by
  induction t with
  | zero => exact perfectlyComplete_unit.map _ _ _ _
  | succ t ih => exact (h.prod ih).map _ _ _ _

end completeness

/-! ## Perfect HVZK and commitment predictability -/

section hvzk

variable {C P Ch R C₁ P₁ Ch₁ R₁ C₂ P₂ Ch₂ R₂ C' P' Ch' R' : Type}

/-- The trivial protocol is perfectly HVZK: both transcripts are the point `((), (), ())`. -/
theorem perfectHVZK_unit :
    (unit : ChallengeVerifyProtocol ProbComp Stmt Wit Unit Unit Unit Unit rel).PerfectHVZK
      unitTranscript := by
  intro x w _
  simp only [realTranscript_probComp, unit, pure_bind]
  change ($ᵗ Unit >>= fun _ => (pure ((), (), ()) : ProbComp _)) =ᵈ unitTranscript x
  exact OracleComp.EvalDistEq.bind_const (spec := unifSpec) _ _

/-- The commitment of `unitTranscript` has predictability `1`, the bound every probability
satisfies. -/
theorem simCommitPredictability_unit :
    (unit : ChallengeVerifyProtocol ProbComp Stmt Wit Unit Unit Unit Unit rel)
      |>.simCommitPredictability unitTranscript 1 :=
  fun _ _ => prEvent_le_one _

/-- Reordering independent draws: the honest run of a product, which draws both commitments,
then both challenges, then both responses, has the distribution of the first protocol's run
followed by the second's. -/
private theorem evalDistEq_interleave {α₁ α₂ β₁ β₂ γ₁ γ₂ δ : Type}
    (c₁ : ProbComp α₁) (c₂ : ProbComp α₂) (u₁ : ProbComp β₁) (u₂ : ProbComp β₂)
    (r₁ : α₁ → β₁ → ProbComp γ₁) (r₂ : α₂ → β₂ → ProbComp γ₂)
    (k : α₁ → α₂ → β₁ → β₂ → γ₁ → γ₂ → δ) :
    (do
      let a ← c₁
      let b ← c₂
      let ω₁ ← u₁
      let ω₂ ← u₂
      let π₁ ← r₁ a ω₁
      let π₂ ← r₂ b ω₂
      pure (k a b ω₁ ω₂ π₁ π₂)) =ᵈ
    (do
      let a ← c₁
      let ω₁ ← u₁
      let π₁ ← r₁ a ω₁
      let b ← c₂
      let ω₂ ← u₂
      let π₂ ← r₂ b ω₂
      pure (k a b ω₁ ω₂ π₁ π₂)) := by
  refine EvalDistEq.bind_right c₁ fun a => ?_
  refine (EvalDistEq.bind_right c₂ fun b => EvalDistEq.bind_right u₁ fun ω₁ =>
    OracleComp.EvalDistEq.bind_bind_swap u₂ (r₁ a ω₁) _).trans ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap c₂ u₁ _).trans ?_
  exact EvalDistEq.bind_right u₁ fun ω₁ => OracleComp.EvalDistEq.bind_bind_swap c₂ (r₁ a ω₁) _

/-- Side-by-side composition preserves perfect HVZK. After reordering independent draws, the
honest transcript is two independent honest transcripts, and each is replaced by its
simulator. -/
theorem PerfectHVZK.prod [SampleableType Ch₁] [SampleableType Ch₂]
    {σ₁ : ChallengeVerifyProtocol ProbComp Stmt Wit C₁ P₁ Ch₁ R₁ rel}
    {σ₂ : ChallengeVerifyProtocol ProbComp Stmt Wit C₂ P₂ Ch₂ R₂ rel}
    {S₁ : Stmt → ProbComp (C₁ × Ch₁ × R₁)} {S₂ : Stmt → ProbComp (C₂ × Ch₂ × R₂)}
    (h₁ : σ₁.PerfectHVZK S₁) (h₂ : σ₂.PerfectHVZK S₂) :
    (σ₁.prod σ₂).PerfectHVZK (prodTranscript S₁ S₂) := by
  intro x w hw
  have hreal : (σ₁.prod σ₂).realTranscript x w =ᵈ
      (do
        let t₁ ← σ₁.realTranscript x w
        let t₂ ← σ₂.realTranscript x w
        pure ((t₁.1, t₂.1), (t₁.2.1, t₂.2.1), (t₁.2.2, t₂.2.2))) := by
    simp only [realTranscript_probComp, ChallengeVerifyProtocol.prod,
      SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]
    exact evalDistEq_interleave _ _ _ _ _ _ _
  refine hreal.trans ?_
  unfold prodTranscript
  exact ((h₁ x w hw).bind_left _).trans
    (EvalDistEq.bind_right _ fun _ => (h₂ x w hw).bind_left _)

/-- Commitment predictability bounds multiply under side-by-side composition: the two simulated
commitments are independent, so a pair is hit with probability at most `β₁ * β₂`. -/
theorem simCommitPredictability_prod
    {σ₁ : ChallengeVerifyProtocol ProbComp Stmt Wit C₁ P₁ Ch₁ R₁ rel}
    {σ₂ : ChallengeVerifyProtocol ProbComp Stmt Wit C₂ P₂ Ch₂ R₂ rel}
    {S₁ : Stmt → ProbComp (C₁ × Ch₁ × R₁)} {S₂ : Stmt → ProbComp (C₂ × Ch₂ × R₂)}
    {β₁ β₂ : ℝ≥0∞} (h₁ : σ₁.simCommitPredictability S₁ β₁)
    (h₂ : σ₂.simCommitPredictability S₂ β₂) :
    (σ₁.prod σ₂).simCommitPredictability (prodTranscript S₁ S₂) (β₁ * β₂) := by
  classical
  intro x y
  unfold prodTranscript
  rw [prEvent_bind_eq_mul_of_ite (S₁ x) _ (fun t₁ => t₁.1 = y.1) _ (S₂ x)
    (fun t₂ => t₂.1 = y.2) fun t₁ => by
      by_cases ht : t₁.1 = y.1 <;> simp [ht, prEvent_norm, Prod.ext_iff]]
  exact mul_le_mul' (h₁ x y.1) (h₂ x y.2)

/-- Transport along equivalences preserves perfect HVZK. The transported challenge is uniform
because `eCh` is a bijection. -/
theorem PerfectHVZK.map [SampleableType Ch] [SampleableType Ch']
    {σ : ChallengeVerifyProtocol ProbComp Stmt Wit C P Ch R rel}
    {S : Stmt → ProbComp (C × Ch × R)} (h : σ.PerfectHVZK S)
    (eC : C ≃ C') (eP : P ≃ P') (eCh : Ch ≃ Ch') (eR : R ≃ R') :
    (σ.map eC eP eCh eR).PerfectHVZK (mapTranscript eC eCh eR S) := by
  intro x w hw
  have hreal : (σ.map eC eP eCh eR).realTranscript x w =ᵈ
      (fun t => (eC t.1, eCh t.2.1, eR t.2.2)) <$> σ.realTranscript x w := by
    simp only [realTranscript_probComp, ChallengeVerifyProtocol.map, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply]
    refine EvalDistEq.bind_right _ fun p => ?_
    have hu := (SampleableType.map_uniformSample_evalDistEq_of_bijective
      (α := Ch) eCh.bijective).symm
    refine (hu.bind_left _).trans ?_
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
      Equiv.symm_apply_apply]
    exact EvalDistEq.rfl
  exact hreal.trans ((h x w hw).map _)

/-- Transport along equivalences preserves a commitment predictability bound: `eC` is
injective, so hitting `y` is hitting `eC.symm y` before transport. -/
theorem simCommitPredictability_map {σ : ChallengeVerifyProtocol ProbComp Stmt Wit C P Ch R rel}
    {S : Stmt → ProbComp (C × Ch × R)} {β : ℝ≥0∞} (h : σ.simCommitPredictability S β)
    (eC : C ≃ C') (eP : P ≃ P') (eCh : Ch ≃ Ch') (eR : R ≃ R') :
    (σ.map eC eP eCh eR).simCommitPredictability (mapTranscript eC eCh eR S) β := by
  intro x y
  unfold mapTranscript
  rw [prEvent_map]
  simpa only [Function.comp_apply, ← Equiv.eq_symm_apply] using h x (eC.symm y)

/-- `t` copies of a perfectly HVZK protocol are perfectly HVZK, with `t` runs of the simulator
(`parallelTranscript`). -/
theorem PerfectHVZK.parallel [SampleableType Ch]
    {σ : ChallengeVerifyProtocol ProbComp Stmt Wit C P Ch R rel}
    {S : Stmt → ProbComp (C × Ch × R)} (h : σ.PerfectHVZK S) (t : ℕ) :
    (σ.parallel t).PerfectHVZK (parallelTranscript S t) := by
  induction t with
  | zero => exact perfectHVZK_unit.map _ _ _ _
  | succ t ih => exact (h.prod ih).map _ _ _ _

/-- Commitment predictability bounds multiply: `t` copies of a protocol with predictability `β`
have predictability `β ^ t`. -/
theorem simCommitPredictability_parallel
    {σ : ChallengeVerifyProtocol ProbComp Stmt Wit C P Ch R rel}
    {S : Stmt → ProbComp (C × Ch × R)} {β : ℝ≥0∞} (h : σ.simCommitPredictability S β) (t : ℕ) :
    (σ.parallel t).simCommitPredictability (parallelTranscript S t) (β ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero]
    exact simCommitPredictability_map simCommitPredictability_unit _ _ _ _
  | succ t ih =>
    rw [pow_succ']
    exact simCommitPredictability_map (simCommitPredictability_prod h ih) _ _ _ _

end hvzk

end ChallengeVerifyProtocol

namespace SigmaProtocol

/-! ## The constructions on Σ-protocols -/

section defs

variable {C P Ch R C₁ P₁ Ch₁ R₁ C₂ P₂ Ch₂ R₂ C' P' Ch' R' : Type}

/-- The trivial Σ-protocol `ChallengeVerifyProtocol.unit`. Its extractor is never run on two
distinct challenges, since there are none, and returns the default witness. -/
@[expose]
def unit [Pure m] [Inhabited Wit] : SigmaProtocol m Stmt Wit Unit Unit Unit Unit rel where
  toChallengeVerifyProtocol := ChallengeVerifyProtocol.unit
  sim _ := pure ()
  extract _ _ _ _ := pure default

/-- `ChallengeVerifyProtocol.prod` of two Σ-protocols, with both commitment simulators run
in turn. Two challenge pairs that differ differ in some half, and the extractor runs the
extractor of the first half in which they differ. -/
@[expose]
def prod [Monad m] [DecidableEq Ch₁] (σ₁ : SigmaProtocol m Stmt Wit C₁ P₁ Ch₁ R₁ rel)
    (σ₂ : SigmaProtocol m Stmt Wit C₂ P₂ Ch₂ R₂ rel) :
    SigmaProtocol m Stmt Wit (C₁ × C₂) (P₁ × P₂) (Ch₁ × Ch₂) (R₁ × R₂) rel where
  toChallengeVerifyProtocol := σ₁.toChallengeVerifyProtocol.prod σ₂.toChallengeVerifyProtocol
  sim x := do
    let a ← σ₁.sim x
    let b ← σ₂.sim x
    pure (a, b)
  extract c r c' r' :=
    if c.1 ≠ c'.1 then σ₁.extract c.1 r.1 c'.1 r'.1 else σ₂.extract c.2 r.2 c'.2 r'.2

/-- `ChallengeVerifyProtocol.map` of a Σ-protocol; the simulator's commitment is transported
and the extractor runs on translated challenges and responses. -/
@[expose]
def map [Functor m] (σ : SigmaProtocol m Stmt Wit C P Ch R rel)
    (eC : C ≃ C') (eP : P ≃ P') (eCh : Ch ≃ Ch') (eR : R ≃ R') :
    SigmaProtocol m Stmt Wit C' P' Ch' R' rel where
  toChallengeVerifyProtocol := σ.toChallengeVerifyProtocol.map eC eP eCh eR
  sim x := eC <$> σ.sim x
  extract c r c' r' := σ.extract (eCh.symm c) (eR.symm r) (eCh.symm c') (eR.symm r')

/-- `t` copies of a Σ-protocol: zero copies is `unit`, and `t + 1` copies are `σ` beside `t`
copies, transported along `Fin.consEquiv`. Its interaction is
`ChallengeVerifyProtocol.parallel` (`toChallengeVerifyProtocol_parallel`). -/
@[expose]
def parallel [Monad m] [Inhabited Wit] [DecidableEq Ch]
    (σ : SigmaProtocol m Stmt Wit C P Ch R rel) :
    (t : ℕ) → SigmaProtocol m Stmt Wit (Fin t → C) (Fin t → P) (Fin t → Ch) (Fin t → R) rel
  | 0 => unit.map (Equiv.ofUnique _ _) (Equiv.ofUnique _ _) (Equiv.ofUnique _ _)
      (Equiv.ofUnique _ _)
  | t + 1 => (σ.prod (σ.parallel t)).map (Fin.consEquiv fun _ => C)
      (Fin.consEquiv fun _ => P) (Fin.consEquiv fun _ => Ch) (Fin.consEquiv fun _ => R)

/-- The interaction of `σ.parallel t` is `t` copies of the interaction of `σ`. -/
@[simp]
theorem toChallengeVerifyProtocol_parallel [Monad m] [Inhabited Wit] [DecidableEq Ch]
    (σ : SigmaProtocol m Stmt Wit C P Ch R rel) (t : ℕ) :
    (σ.parallel t).toChallengeVerifyProtocol = σ.toChallengeVerifyProtocol.parallel t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact congrArg (fun τ => (σ.toChallengeVerifyProtocol.prod τ).map
      (Fin.consEquiv fun _ => C) (Fin.consEquiv fun _ => P) (Fin.consEquiv fun _ => Ch)
      (Fin.consEquiv fun _ => R)) ih

end defs

/-! ## Special soundness -/

section speciallySound

variable [MonadAttach m] {C P Ch R C₁ P₁ Ch₁ R₁ C₂ P₂ Ch₂ R₂ C' P' Ch' R' : Type}

/-- The trivial Σ-protocol is specially sound, vacuously: its challenge space has one
element. -/
theorem speciallySound_unit [Pure m] [Inhabited Wit] :
    (unit : SigmaProtocol m Stmt Wit Unit Unit Unit Unit rel).SpeciallySound :=
  fun _ _ _ _ _ _ hne => absurd rfl hne

/-- Side-by-side composition preserves special soundness: distinct challenge pairs differ in
some half, and the extractor of that half returns valid witnesses. -/
theorem SpeciallySound.prod [Monad m] [DecidableEq Ch₁]
    {σ₁ : SigmaProtocol m Stmt Wit C₁ P₁ Ch₁ R₁ rel}
    {σ₂ : SigmaProtocol m Stmt Wit C₂ P₂ Ch₂ R₂ rel}
    (h₁ : σ₁.SpeciallySound) (h₂ : σ₂.SpeciallySound) : (σ₁.prod σ₂).SpeciallySound := by
  intro x y c c' r r' hne hv hv' w hw
  simp only [SigmaProtocol.prod, ChallengeVerifyProtocol.prod, Bool.and_eq_true] at hv hv' hw
  by_cases h : c.1 = c'.1
  · rw [ite_eq_right_of_eq_false _ _ (by simp [h])] at hw
    exact h₂ x y.2 c.2 c'.2 r.2 r'.2 (fun h2 => hne (Prod.ext h h2)) hv.2 hv'.2 w hw
  · rw [ite_eq_left_of_eq_true _ _ (by simp [h])] at hw
    exact h₁ x y.1 c.1 c'.1 r.1 r'.1 h hv.1 hv'.1 w hw

/-- Transport along equivalences preserves special soundness: distinct transported challenges
come from distinct challenges. -/
theorem SpeciallySound.map [Functor m] {σ : SigmaProtocol m Stmt Wit C P Ch R rel}
    (h : σ.SpeciallySound) (eC : C ≃ C') (eP : P ≃ P') (eCh : Ch ≃ Ch') (eR : R ≃ R') :
    (σ.map eC eP eCh eR).SpeciallySound :=
  fun x y c c' r r' hne hv hv' w hw =>
    h x (eC.symm y) (eCh.symm c) (eCh.symm c') (eR.symm r) (eR.symm r')
      (fun heq => hne (eCh.symm.injective heq)) hv hv' w hw

/-- `t` copies of a specially sound Σ-protocol are specially sound. -/
theorem SpeciallySound.parallel [Monad m] [Inhabited Wit] [DecidableEq Ch]
    {σ : SigmaProtocol m Stmt Wit C P Ch R rel} (h : σ.SpeciallySound) (t : ℕ) :
    (σ.parallel t).SpeciallySound := by
  induction t with
  | zero => exact speciallySound_unit.map _ _ _ _
  | succ t ih => exact (h.prod ih).map _ _ _ _

end speciallySound

end SigmaProtocol
