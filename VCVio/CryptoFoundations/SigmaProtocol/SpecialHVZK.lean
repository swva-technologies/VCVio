/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Hall
-/

module

public import VCVio.CryptoFoundations.SigmaProtocol.Parallel

/-!
# Special HVZK and restricted challenge sets

A protocol has special honest-verifier zero-knowledge when a simulator is given the statement and
the challenge. It must reproduce the joint distribution of the honest commitment and the honest
response to that challenge. Perfect HVZK for the uniform challenge follows from it, and so does
perfect HVZK for challenges drawn from any other distribution. In particular it gives perfect
HVZK for `ChallengeVerifyProtocol.restrictChallenges`. That protocol draws the challenge
uniformly from a subset, such as the fixed-weight challenge vectors of LESS and MEDS.

## Main definitions

* `ChallengeVerifyProtocol.honestCommitResponse σ x w c`: the honest commitment and response to
  the challenge `c`.
* `ChallengeVerifyProtocol.SpecialHVZK σ S`: for valid `(x, w)` and every challenge `c`, the
  honest commitment and response to `c` are distributed as `S x c`.
* `ChallengeVerifyProtocol.specialSimCommitPredictability σ S β`: whatever the statement and the
  challenge, no commitment of `S` has probability above `β`.
* `ChallengeVerifyProtocol.restrictTranscript S encode`: the transcript simulator that draws `c`
  uniformly and runs `S` at `encode c`.

## Main statements

* `ChallengeVerifyProtocol.SpecialHVZK.restrictChallenges` and
  `ChallengeVerifyProtocol.simCommitPredictability_restrictChallenges`: the protocol restricted
  along any `encode` is perfectly HVZK, and its simulator keeps the predictability bound.
* Special HVZK and special predictability are preserved by `unit`, `prod`, `map` and
  `parallel`; predictability bounds multiply under `prod`.
-/

public section

universe u

open OracleSpec OracleComp
open scoped ENNReal

variable {m : Type → Type u} {Stmt Wit : Type} {rel : Stmt → Wit → Bool}

namespace ChallengeVerifyProtocol

section defs

variable {Commit PrvState Chal Resp : Type}

/-- The honest commitment and response to the fixed challenge `c`. -/
@[expose]
def honestCommitResponse [Monad m]
    (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (x : Stmt) (w : Wit) (c : Chal) : m (Commit × Resp) := do
  let p ← σ.commit x w
  let π ← σ.respond x w p.2 c
  pure (p.1, π)

/-- Special honest-verifier zero-knowledge. For every valid statement-witness pair and every
challenge `c`, the honest commitment and response to `c` are distributed as `S x c`. The
simulator `S` sees only the statement and the challenge. -/
@[expose]
def SpecialHVZK [Monad m] [EvalDistSemantics m]
    (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (S : Stmt → Chal → m (Commit × Resp)) : Prop :=
  ∀ x w, rel x w = true → ∀ c, σ.honestCommitResponse x w c =ᵈ S x c

/-- Special commitment predictability: for every statement and every challenge, no commitment
of `S` has probability above `β`. As for `simCommitPredictability`, the protocol argument is
present only for field notation. -/
@[expose]
def specialSimCommitPredictability [Monad m] [EvalDistSemantics m]
    (_σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (S : Stmt → Chal → m (Commit × Resp)) (β : ℝ≥0∞) : Prop :=
  ∀ x c y, Pr{let t ← S x c}[t.1 = y] ≤ β

/-- The transcript simulator for challenges drawn uniformly from `C` and encoded by `encode`:
draw `c`, then run `S` at `encode c`. -/
@[expose]
def restrictTranscript {C : Type} [SampleableType C]
    (S : Stmt → Chal → ProbComp (Commit × Resp)) (encode : C → Chal) (x : Stmt) :
    ProbComp (Commit × C × Resp) := do
  let c ← $ᵗ C
  let t ← S x (encode c)
  pure (t.1, c, t.2)

end defs

/-! ## Restricted challenges -/

section restrict

variable {Commit PrvState Chal Resp C : Type} [SampleableType C]
  {σ : ChallengeVerifyProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel}
  {S : Stmt → Chal → ProbComp (Commit × Resp)}

/-- With special HVZK, the protocol restricted to challenges `encode c`, for `c` uniform in
`C`, is perfectly HVZK. The honest run draws the commitment before the challenge. The two
draws are independent and can be swapped. The rest is the special simulator at
`encode c`. -/
theorem SpecialHVZK.restrictChallenges (h : σ.SpecialHVZK S) (encode : C → Chal) :
    (σ.restrictChallenges encode).PerfectHVZK (restrictTranscript S encode) := by
  intro x w hw
  simp only [realTranscript_probComp, restrictTranscript]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
    (EvalDistEq.bind_right _ fun c => ?_)
  have hc := (h x w hw (encode c)).bind_left fun t => (pure (t.1, c, t.2) : ProbComp _)
  simpa only [honestCommitResponse, bind_assoc, pure_bind,
    ChallengeVerifyProtocol.restrictChallenges] using hc

/-- With special predictability `β`, the commitment of the restricted simulator has
predictability `β`: the bound holds for each challenge, hence for their average. -/
theorem simCommitPredictability_restrictChallenges {β : ℝ≥0∞}
    (h : σ.specialSimCommitPredictability S β) (encode : C → Chal) :
    (σ.restrictChallenges encode).simCommitPredictability (restrictTranscript S encode) β := by
  intro x y
  unfold restrictTranscript
  refine prEvent_bind_le_of_forall_le _ _ (fun t : Commit × C × Resp => t.1 = y) fun c => ?_
  simpa only [prEvent_norm] using h x (encode c) y

end restrict

/-! ## Preservation by products and parallel repetition -/

section constructions

variable {C P Ch R C₁ P₁ Ch₁ R₁ C₂ P₂ Ch₂ R₂ C' P' Ch' R' : Type}

/-- The special simulator of `unit`. -/
@[expose]
def unitSpecialSim [Pure m] (_x : Stmt) (_c : Unit) : m (Unit × Unit) := pure ((), ())

/-- The special simulator of `prod`: the two special simulators, run on the two halves of the
challenge. -/
@[expose]
def prodSpecialSim [Monad m] (S₁ : Stmt → Ch₁ → m (C₁ × R₁)) (S₂ : Stmt → Ch₂ → m (C₂ × R₂))
    (x : Stmt) (c : Ch₁ × Ch₂) : m ((C₁ × C₂) × (R₁ × R₂)) := do
  let t₁ ← S₁ x c.1
  let t₂ ← S₂ x c.2
  pure ((t₁.1, t₂.1), (t₁.2, t₂.2))

/-- The special simulator of `map`: translate the challenge back, simulate, and transport the
result. -/
@[expose]
def mapSpecialSim [Functor m] (eC : C ≃ C') (eCh : Ch ≃ Ch') (eR : R ≃ R')
    (S : Stmt → Ch → m (C × R)) (x : Stmt) (c : Ch') : m (C' × R') :=
  (fun t => (eC t.1, eR t.2)) <$> S x (eCh.symm c)

/-- The special simulator of `parallel σ t`: one run of `S` per coordinate of the
challenge. -/
@[expose]
def parallelSpecialSim [Monad m] (S : Stmt → Ch → m (C × R)) :
    (t : ℕ) → Stmt → (Fin t → Ch) → m ((Fin t → C) × (Fin t → R))
  | 0 => mapSpecialSim (Equiv.ofUnique _ _) (Equiv.ofUnique _ _) (Equiv.ofUnique _ _)
      unitSpecialSim
  | t + 1 => mapSpecialSim (Fin.consEquiv fun _ => C) (Fin.consEquiv fun _ => Ch)
      (Fin.consEquiv fun _ => R) (prodSpecialSim S (parallelSpecialSim S t))

/-- The trivial protocol has special HVZK. -/
theorem specialHVZK_unit :
    (unit : ChallengeVerifyProtocol ProbComp Stmt Wit Unit Unit Unit Unit rel).SpecialHVZK
      unitSpecialSim := by
  intro x w _ c
  simp only [honestCommitResponse, unit, pure_bind]
  exact EvalDistEq.rfl

/-- The special simulator of the trivial protocol has predictability `1`. -/
theorem specialSimCommitPredictability_unit :
    (unit : ChallengeVerifyProtocol ProbComp Stmt Wit Unit Unit Unit Unit rel)
      |>.specialSimCommitPredictability unitSpecialSim 1 :=
  fun _ _ _ => prEvent_le_one _

/-- Side-by-side composition preserves special HVZK. The second commitment does not depend on
the first response, so the honest run is the two honest runs one after the other. -/
theorem SpecialHVZK.prod {σ₁ : ChallengeVerifyProtocol ProbComp Stmt Wit C₁ P₁ Ch₁ R₁ rel}
    {σ₂ : ChallengeVerifyProtocol ProbComp Stmt Wit C₂ P₂ Ch₂ R₂ rel}
    {S₁ : Stmt → Ch₁ → ProbComp (C₁ × R₁)} {S₂ : Stmt → Ch₂ → ProbComp (C₂ × R₂)}
    (h₁ : σ₁.SpecialHVZK S₁) (h₂ : σ₂.SpecialHVZK S₂) :
    (σ₁.prod σ₂).SpecialHVZK (prodSpecialSim S₁ S₂) := by
  intro x w hw c
  have hsplit : (σ₁.prod σ₂).honestCommitResponse x w c =ᵈ
      (do
        let t₁ ← σ₁.honestCommitResponse x w c.1
        let t₂ ← σ₂.honestCommitResponse x w c.2
        pure ((t₁.1, t₂.1), (t₁.2, t₂.2))) := by
    simp only [honestCommitResponse, ChallengeVerifyProtocol.prod, bind_assoc, pure_bind]
    exact EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_bind_swap _ _ _
  refine hsplit.trans ?_
  unfold prodSpecialSim
  exact ((h₁ x w hw c.1).bind_left _).trans
    (EvalDistEq.bind_right _ fun _ => (h₂ x w hw c.2).bind_left _)

/-- Special predictability bounds multiply under side-by-side composition. -/
theorem specialSimCommitPredictability_prod
    {σ₁ : ChallengeVerifyProtocol ProbComp Stmt Wit C₁ P₁ Ch₁ R₁ rel}
    {σ₂ : ChallengeVerifyProtocol ProbComp Stmt Wit C₂ P₂ Ch₂ R₂ rel}
    {S₁ : Stmt → Ch₁ → ProbComp (C₁ × R₁)} {S₂ : Stmt → Ch₂ → ProbComp (C₂ × R₂)}
    {β₁ β₂ : ℝ≥0∞} (h₁ : σ₁.specialSimCommitPredictability S₁ β₁)
    (h₂ : σ₂.specialSimCommitPredictability S₂ β₂) :
    (σ₁.prod σ₂).specialSimCommitPredictability (prodSpecialSim S₁ S₂) (β₁ * β₂) := by
  classical
  intro x c y
  unfold prodSpecialSim
  rw [prEvent_bind_eq_mul_of_ite (S₁ x c.1) _ (fun t₁ => t₁.1 = y.1) _ (S₂ x c.2)
    (fun t₂ => t₂.1 = y.2) fun t₁ => by
      by_cases ht : t₁.1 = y.1 <;> simp [ht, prEvent_norm, Prod.ext_iff]]
  exact mul_le_mul' (h₁ x c.1 y.1) (h₂ x c.2 y.2)

/-- Transport along equivalences preserves special HVZK. -/
theorem SpecialHVZK.map {σ : ChallengeVerifyProtocol ProbComp Stmt Wit C P Ch R rel}
    {S : Stmt → Ch → ProbComp (C × R)} (h : σ.SpecialHVZK S)
    (eC : C ≃ C') (eP : P ≃ P') (eCh : Ch ≃ Ch') (eR : R ≃ R') :
    (σ.map eC eP eCh eR).SpecialHVZK (mapSpecialSim eC eCh eR S) := by
  intro x w hw c
  have hren : (σ.map eC eP eCh eR).honestCommitResponse x w c =ᵈ
      (fun t => (eC t.1, eR t.2)) <$> σ.honestCommitResponse x w (eCh.symm c) := by
    simp only [honestCommitResponse, ChallengeVerifyProtocol.map, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply, Equiv.symm_apply_apply]
    exact EvalDistEq.rfl
  exact hren.trans ((h x w hw (eCh.symm c)).map _)

/-- Transport along equivalences preserves special predictability. -/
theorem specialSimCommitPredictability_map
    {σ : ChallengeVerifyProtocol ProbComp Stmt Wit C P Ch R rel}
    {S : Stmt → Ch → ProbComp (C × R)} {β : ℝ≥0∞} (h : σ.specialSimCommitPredictability S β)
    (eC : C ≃ C') (eP : P ≃ P') (eCh : Ch ≃ Ch') (eR : R ≃ R') :
    (σ.map eC eP eCh eR).specialSimCommitPredictability (mapSpecialSim eC eCh eR S) β := by
  intro x c y
  unfold mapSpecialSim
  rw [prEvent_map]
  simpa only [Function.comp_apply, ← Equiv.eq_symm_apply] using h x (eCh.symm c) (eC.symm y)

/-- `t` copies of a protocol with special HVZK have special HVZK. -/
theorem SpecialHVZK.parallel {σ : ChallengeVerifyProtocol ProbComp Stmt Wit C P Ch R rel}
    {S : Stmt → Ch → ProbComp (C × R)} (h : σ.SpecialHVZK S) (t : ℕ) :
    (σ.parallel t).SpecialHVZK (parallelSpecialSim S t) := by
  induction t with
  | zero => exact specialHVZK_unit.map _ _ _ _
  | succ t ih => exact (h.prod ih).map _ _ _ _

/-- `t` copies of a special simulator with predictability `β` have predictability `β ^ t`. -/
theorem specialSimCommitPredictability_parallel
    {σ : ChallengeVerifyProtocol ProbComp Stmt Wit C P Ch R rel}
    {S : Stmt → Ch → ProbComp (C × R)} {β : ℝ≥0∞} (h : σ.specialSimCommitPredictability S β)
    (t : ℕ) : (σ.parallel t).specialSimCommitPredictability (parallelSpecialSim S t) (β ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero]
    exact specialSimCommitPredictability_map specialSimCommitPredictability_unit _ _ _ _
  | succ t ih =>
    rw [pow_succ']
    exact specialSimCommitPredictability_map (specialSimCommitPredictability_prod h ih) _ _ _ _

end constructions

end ChallengeVerifyProtocol
