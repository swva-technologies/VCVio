/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Hall
-/

module

public import VCVio.CryptoFoundations.FiatShamir.RoundByRound
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-!
# The honest prover of the multi-round Fiat–Shamir transform

A transcript of the transform fixes, for each round, the prover's message and the challenge, and
with the statement it determines the random-oracle query of every round (`fsPoint`). This file
defines

* `fsContext`, `fsPoint`: the contexts and the random-oracle queries of a transcript;
* `fsProgram`: the cache with a transcript's challenges written at its queries;
* `FSProver`: an interactive prover, `FSProver.fsSignTranscript` its run against the random
  oracle and `FSProver.honestTranscript` its run against fresh challenges.

The main result, `FSProver.measureETVDist_fsSign_le`, compares the two ways of answering a signing
query from a random-oracle cache `cache`: running the prover against the random oracle, and
programming the cache with a transcript drawn by a simulator. If the simulator is within `ζ` of
the honest transcript, and each round's query of an honest transcript hits a fixed point with
probability at most `β`, the two are within `ζ + rounds * β * cache.enncard` in total variation.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace RoundByRound.KnowledgeExtractionFamily

variable {rounds : ℕ} (games : KnowledgeExtractionFamily rounds)

/-! ## Transcripts -/

/-- A Fiat–Shamir proof with the challenges of its rounds. -/
abbrev FSTranscript : Type := games.FSProof × ((round : Fin rounds) → games.Challenge round)

/-- The context after the first `stage` rounds of a transcript with the given messages and
challenges. -/
@[expose] def fsContext (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round) :
    (stage : ℕ) → (h : stage ≤ rounds) → games.Context ⟨stage, by omega⟩
  | 0, _ => games.initialContext input
  | stage + 1, h =>
      games.extend ⟨stage, by omega⟩ (fsContext input messages challenges stage (by omega))
        (messages ⟨stage, by omega⟩) (challenges ⟨stage, by omega⟩)

/-- The random-oracle query of a round of a transcript: the round, the context before it and the
round's message. -/
@[expose, reducible] def fsPoint (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round) (round : Fin rounds) :
    games.FSQuery :=
  ⟨round, games.fsContext input messages challenges round.val round.isLt.le, messages round⟩

/-- The cache with the challenges of the first `stage` rounds of a transcript written at the
rounds' queries, overwriting earlier answers. -/
@[expose] def fsProgramUpTo [DecidableEq games.FSQuery] (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round)
    (cache : games.fsSpec.QueryCache) : (stage : ℕ) → stage ≤ rounds → games.fsSpec.QueryCache
  | 0, _ => cache
  | stage + 1, h =>
      (fsProgramUpTo input messages challenges cache stage (by omega)).cacheQuery
        (games.fsPoint input messages challenges ⟨stage, by omega⟩)
        (challenges ⟨stage, by omega⟩)

/-- The cache with every challenge of a transcript written at its round's query. -/
@[expose] def fsProgram [DecidableEq games.FSQuery] (input : games.Statement)
    (proof : games.FSProof)
    (challenges : (round : Fin rounds) → games.Challenge round)
    (cache : games.fsSpec.QueryCache) : games.fsSpec.QueryCache :=
  games.fsProgramUpTo input proof.messages challenges cache rounds le_rfl

/-- Whether the cache answers the query of one of the first `stage` rounds of a transcript. -/
@[expose] def fsHitUpTo (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round)
    (cache : games.fsSpec.QueryCache) : (stage : ℕ) → stage ≤ rounds → Bool
  | 0, _ => false
  | stage + 1, h =>
      fsHitUpTo input messages challenges cache stage (by omega) ||
        (cache (games.fsPoint input messages challenges ⟨stage, by omega⟩)).isSome

/-- `fsHitUpTo` holds when the cache answers the query of one of the first `stage` rounds. -/
theorem fsHitUpTo_eq_true_iff (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round)
    (cache : games.fsSpec.QueryCache) :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      games.fsHitUpTo input messages challenges cache stage h = true ↔
        ∃ round : Fin rounds, round.val < stage ∧
          (cache (games.fsPoint input messages challenges round)).isSome
  | 0, _ => by simp [fsHitUpTo]
  | stage + 1, h => by
    rw [fsHitUpTo, Bool.or_eq_true, fsHitUpTo_eq_true_iff input messages challenges cache stage]
    constructor
    · rintro (⟨round, hlt, hs⟩ | hs)
      · exact ⟨round, by omega, hs⟩
      · exact ⟨⟨stage, by omega⟩, by simp, hs⟩
    · rintro ⟨round, hlt, hs⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | heq
      · exact Or.inl ⟨round, hlt, hs⟩
      · right
        rwa [show round = ⟨stage, by omega⟩ from Fin.ext heq] at hs

/-! ### Changing a later round -/

section update

/-- The contexts of the first `stage` rounds do not depend on the messages of later rounds. -/
theorem fsContext_update_messages (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round) (round : Fin rounds)
    (message : games.Message round) :
    ∀ (stage : ℕ) (h : stage ≤ round.val),
      games.fsContext input (Function.update messages round message) challenges stage
          (h.trans round.isLt.le) =
        games.fsContext input messages challenges stage (h.trans round.isLt.le)
  | 0, _ => rfl
  | stage + 1, h => by
    have hne : (⟨stage, by omega⟩ : Fin rounds) ≠ round := fun he => by
      rw [← he] at h; simp at h
    simp only [fsContext, Function.update_of_ne hne,
      fsContext_update_messages input messages challenges round message stage (by omega)]

/-- The contexts of the first `stage` rounds do not depend on the challenges of later rounds. -/
theorem fsContext_update_challenges (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round) (round : Fin rounds)
    (challenge : games.Challenge round) :
    ∀ (stage : ℕ) (h : stage ≤ round.val),
      games.fsContext input messages (Function.update challenges round challenge) stage
          (h.trans round.isLt.le) =
        games.fsContext input messages challenges stage (h.trans round.isLt.le)
  | 0, _ => rfl
  | stage + 1, h => by
    have hne : (⟨stage, by omega⟩ : Fin rounds) ≠ round := fun he => by
      rw [← he] at h; simp at h
    simp only [fsContext, Function.update_of_ne hne,
      fsContext_update_challenges input messages challenges round challenge stage (by omega)]

/-- The query of a round does not depend on the messages and challenges of later rounds. -/
theorem fsPoint_update (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round) (round : Fin rounds)
    (message : games.Message round) (challenge : games.Challenge round)
    (round' : Fin rounds) (h : round'.val ≤ round.val) :
    games.fsPoint input (Function.update messages round message)
        (Function.update challenges round challenge) round' =
      if round' = round then ⟨round', games.fsContext input messages challenges round'.val
        round'.isLt.le, Function.update messages round message round'⟩
      else games.fsPoint input messages challenges round' := by
  unfold fsPoint
  rw [fsContext_update_messages games input messages _ round message round'.val h,
    fsContext_update_challenges games input messages challenges round challenge round'.val h]
  split_ifs with he
  · rfl
  · rw [Function.update_of_ne he]

/-- Programming the first `stage` rounds does not depend on the messages and challenges of
later rounds. -/
theorem fsProgramUpTo_update [DecidableEq games.FSQuery] (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round) (round : Fin rounds)
    (message : games.Message round) (challenge : games.Challenge round)
    (cache : games.fsSpec.QueryCache) :
    ∀ (stage : ℕ) (h : stage ≤ round.val),
      games.fsProgramUpTo input (Function.update messages round message)
          (Function.update challenges round challenge) cache stage (h.trans round.isLt.le) =
        games.fsProgramUpTo input messages challenges cache stage (h.trans round.isLt.le)
  | 0, _ => rfl
  | stage + 1, h => by
    have hne : (⟨stage, by omega⟩ : Fin rounds) ≠ round := fun he => by
      rw [← he] at h; simp at h
    simp only [fsProgramUpTo]
    unfold fsPoint
    rw [fsProgramUpTo_update input messages challenges round message challenge cache stage
      (by omega), fsContext_update_messages games input messages _ round message stage
      (by omega), fsContext_update_challenges games input messages challenges round challenge
      stage (by omega), Function.update_of_ne hne, Function.update_of_ne hne]

/-- Whether the cache answers one of the first `stage` queries does not depend on the messages
and challenges of later rounds. -/
theorem fsHitUpTo_update (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round) (round : Fin rounds)
    (message : games.Message round) (challenge : games.Challenge round)
    (cache : games.fsSpec.QueryCache) :
    ∀ (stage : ℕ) (h : stage ≤ round.val),
      games.fsHitUpTo input (Function.update messages round message)
          (Function.update challenges round challenge) cache stage (h.trans round.isLt.le) =
        games.fsHitUpTo input messages challenges cache stage (h.trans round.isLt.le)
  | 0, _ => rfl
  | stage + 1, h => by
    have hne : (⟨stage, by omega⟩ : Fin rounds) ≠ round := fun he => by
      rw [← he] at h; simp at h
    simp only [fsHitUpTo]
    unfold fsPoint
    rw [fsHitUpTo_update input messages challenges round message challenge cache stage
      (by omega), fsContext_update_messages games input messages _ round message stage
      (by omega), fsContext_update_challenges games input messages challenges round challenge
      stage (by omega), Function.update_of_ne hne]

end update

/-- Writing the first `stage` rounds of a transcript leaves the cache unchanged at the queries of
later rounds. -/
theorem fsProgramUpTo_apply_of_le [DecidableEq games.FSQuery] (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round)
    (cache : games.fsSpec.QueryCache) :
    ∀ (stage : ℕ) (h : stage ≤ rounds) (query : games.FSQuery), stage ≤ query.1.val →
      games.fsProgramUpTo input messages challenges cache stage h query = cache query
  | 0, _, _, _ => rfl
  | stage + 1, h, query, hq => by
    rw [fsProgramUpTo, QueryCache.cacheQuery_of_ne _ _ fun he => by
      rw [he] at hq; simp at hq]
    exact fsProgramUpTo_apply_of_le input messages challenges cache stage (by omega) query
      (by omega)

/-! ## The prover -/

/-- An interactive prover for the family, holding a secret of type `SK`. It starts from the
statement and the secret, chooses each round's message from its state and the context before the
round, and ends with the final message. -/
structure FSProver (SK : Type) where
  /-- The prover's state between rounds. -/
  State : Type
  /-- The initial state. -/
  start : games.Statement → SK → ProbComp State
  /-- The message of a round, and the next state. -/
  next : (round : Fin rounds) → State → games.Context round.castSucc →
    ProbComp (games.Message round × State)
  /-- The final message, from the terminal context. -/
  finish : State → games.Context (Fin.last rounds) → ProbComp games.FinalMessage

/-- Answering a fresh challenge at every random-oracle query, and forwarding uniform sampling. -/
@[expose] def fsFreshImpl : QueryImpl (unifSpec + games.fsSpec) ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp +
    (⟨fun query => games.sampleChallenge query.1⟩ : QueryImpl games.fsSpec ProbComp)

/-- Answering challenge queries freshly leaves a lifted `ProbComp` unchanged. -/
theorem simulateQ_fsFreshImpl_liftM {α : Type} (oa : ProbComp α) :
    simulateQ games.fsFreshImpl (liftM oa : OracleComp (unifSpec + games.fsSpec) α) = oa := by
  rw [fsFreshImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_ofLift_eq_self]

namespace FSProver

variable {games} {SK : Type} (P : games.FSProver SK)
variable [∀ round, Inhabited (games.Message round)] [∀ round, Inhabited (games.Challenge round)]

/-- The prover's first `stage` rounds against the random oracle, from the state `state`: each
round's challenge is the oracle's answer at the round's query. It returns the state, the
messages and the challenges, with default entries at the later rounds. -/
@[expose] def walk (input : games.Statement) (state : P.State) :
    (stage : ℕ) → stage ≤ rounds →
      OracleComp (unifSpec + games.fsSpec)
        (P.State × ((round : Fin rounds) → games.Message round) ×
          ((round : Fin rounds) → games.Challenge round))
  | 0, _ => pure (state, default, default)
  | stage + 1, h => do
      let w ← walk input state stage (by omega)
      let context := games.fsContext input w.2.1 w.2.2 stage (by omega)
      let step ← (liftM (P.next ⟨stage, by omega⟩ w.1 context) :
        OracleComp (unifSpec + games.fsSpec) _)
      let challenge ← query (spec := unifSpec + games.fsSpec)
        (Sum.inr ⟨⟨stage, by omega⟩, context, step.1⟩)
      return (step.2, Function.update w.2.1 ⟨stage, by omega⟩ step.1,
        Function.update w.2.2 ⟨stage, by omega⟩ challenge)

/-- The prover's run against the random oracle: the proof, with the challenges of its rounds. -/
@[expose] def fsSignTranscript (input : games.Statement) (secret : SK) :
    OracleComp (unifSpec + games.fsSpec)
      (games.FSProof × ((round : Fin rounds) → games.Challenge round)) := do
  let state ← (liftM (P.start input secret) : OracleComp (unifSpec + games.fsSpec) _)
  let w ← P.walk input state rounds le_rfl
  let final ← (liftM (P.finish w.1 (games.fsContext input w.2.1 w.2.2 rounds le_rfl)) :
    OracleComp (unifSpec + games.fsSpec) _)
  return (⟨w.2.1, final⟩, w.2.2)

/-- The Fiat–Shamir proof of the prover. -/
@[expose] def fsSign (input : games.Statement) (secret : SK) :
    OracleComp (unifSpec + games.fsSpec) games.FSProof :=
  Prod.fst <$> P.fsSignTranscript input secret

/-- The prover's transcript against fresh challenges: the proof and the challenges. -/
@[expose] def honestTranscript (input : games.Statement) (secret : SK) :
    ProbComp (games.FSProof × ((round : Fin rounds) → games.Challenge round)) :=
  simulateQ games.fsFreshImpl (P.fsSignTranscript input secret)

end FSProver

/-! ## Answering the prover's queries -/

section handlers

variable [DecidableEq games.FSQuery]

/-- The random oracle, with a flag set when a query is already answered by the cache. -/
@[expose] def fsHitImpl :
    QueryImpl (unifSpec + games.fsSpec) (StateT (games.fsSpec.QueryCache × Bool) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (games.fsSpec.QueryCache × Bool) ProbComp) +
    (⟨fun query => StateT.mk fun s => match s.1 query with
      | some v => pure (v, (s.1, true))
      | none => (fun v => (v, (s.1.cacheQuery query v, s.2))) <$>
          games.sampleChallenge query.1⟩ :
      QueryImpl games.fsSpec (StateT (games.fsSpec.QueryCache × Bool) ProbComp))

/-- Fresh challenges written to the cache, overwriting it, with a flag set when a query is
already answered by the cache. -/
@[expose] def fsOverwriteImpl :
    QueryImpl (unifSpec + games.fsSpec) (StateT (games.fsSpec.QueryCache × Bool) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (games.fsSpec.QueryCache × Bool) ProbComp) +
    (⟨fun query => StateT.mk fun s =>
      (fun v => (v, (s.1.cacheQuery query v, s.2 || (s.1 query).isSome))) <$>
        games.sampleChallenge query.1⟩ :
      QueryImpl games.fsSpec (StateT (games.fsSpec.QueryCache × Bool) ProbComp))

attribute [local instance] fsSpec.sampleable

/-- Dropping its flag, `fsHitImpl` is the random oracle. -/
theorem map_run_simulateQ_fsHitImpl {α : Type} (oa : OracleComp (unifSpec + games.fsSpec) α)
    (cache : games.fsSpec.QueryCache) (b : Bool) :
    Prod.map id Prod.fst <$> (simulateQ games.fsHitImpl oa).run (cache, b) =
      (simulateQ games.fsSpec.romImpl oa).run cache := by
  refine map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (fun t s => ?_) oa (cache, b)
  rcases t with n | query
  · simp [fsHitImpl, unifFwdImpl]
  · rcases s with ⟨c, b⟩
    rw [OracleSpec.romImpl_apply_inr, randomOracle.run_eq]
    simp only [fsHitImpl, QueryImpl.add_apply_inr, StateT.run_mk]
    cases c query <;> simp [sampleChallenge, Functor.map_map]

/-- A lifted `ProbComp` run under `fsOverwriteImpl` samples it and leaves the state
unchanged. -/
theorem run_simulateQ_fsOverwriteImpl_liftM {α : Type} (oa : ProbComp α)
    (s : games.fsSpec.QueryCache × Bool) :
    (simulateQ games.fsOverwriteImpl (liftM oa : OracleComp (unifSpec + games.fsSpec) α)).run s =
      (·, s) <$> oa := by
  rw [fsOverwriteImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget,
    simulateQ_ofLift_eq_self]
  simp

/-- One more round of a transcript, written over the cache. -/
theorem fsProgramUpTo_succ_update (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round)
    (cache : games.fsSpec.QueryCache) (stage : ℕ) (h : stage + 1 ≤ rounds)
    (message : games.Message ⟨stage, by omega⟩) (challenge : games.Challenge ⟨stage, by omega⟩) :
    games.fsProgramUpTo input (Function.update messages ⟨stage, by omega⟩ message)
        (Function.update challenges ⟨stage, by omega⟩ challenge) cache (stage + 1) h =
      (games.fsProgramUpTo input messages challenges cache stage (by omega)).cacheQuery
        ⟨⟨stage, by omega⟩, games.fsContext input messages challenges stage (by omega), message⟩
        challenge := by
  simp only [fsProgramUpTo]
  unfold fsPoint
  rw [fsProgramUpTo_update games input messages challenges ⟨stage, by omega⟩ message challenge
    cache stage le_rfl, fsContext_update_messages games input messages _ ⟨stage, by omega⟩
    message stage le_rfl, fsContext_update_challenges games input messages challenges
    ⟨stage, by omega⟩ challenge stage le_rfl, Function.update_self, Function.update_self]

/-- One more round of a transcript, checked against the cache. -/
theorem fsHitUpTo_succ_update (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round)
    (cache : games.fsSpec.QueryCache) (stage : ℕ) (h : stage + 1 ≤ rounds)
    (message : games.Message ⟨stage, by omega⟩) (challenge : games.Challenge ⟨stage, by omega⟩) :
    games.fsHitUpTo input (Function.update messages ⟨stage, by omega⟩ message)
        (Function.update challenges ⟨stage, by omega⟩ challenge) cache (stage + 1) h =
      (games.fsHitUpTo input messages challenges cache stage (by omega) ||
        (games.fsProgramUpTo input messages challenges cache stage (by omega)
          ⟨⟨stage, by omega⟩, games.fsContext input messages challenges stage (by omega),
            message⟩).isSome) := by
  rw [fsProgramUpTo_apply_of_le games input messages challenges cache stage (by omega) _ le_rfl]
  simp only [fsHitUpTo]
  unfold fsPoint
  rw [fsHitUpTo_update games input messages challenges ⟨stage, by omega⟩ message challenge
    cache stage le_rfl, fsContext_update_messages games input messages _ ⟨stage, by omega⟩
    message stage le_rfl, fsContext_update_challenges games input messages challenges
    ⟨stage, by omega⟩ challenge stage le_rfl, Function.update_self]

namespace FSProver

variable {games} {SK : Type} (P : games.FSProver SK)
variable [∀ round, Inhabited (games.Message round)] [∀ round, Inhabited (games.Challenge round)]

/-- Writing fresh challenges over the cache, the prover's walk is its walk against fresh
challenges, followed by writing the transcript over the cache. -/
theorem run_simulateQ_fsOverwriteImpl_walk (input : games.Statement) (state : P.State)
    (cache : games.fsSpec.QueryCache) (b : Bool) :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      (simulateQ games.fsOverwriteImpl (P.walk input state stage h)).run (cache, b) =
        (fun w => (w, (games.fsProgramUpTo input w.2.1 w.2.2 cache stage h,
          b || games.fsHitUpTo input w.2.1 w.2.2 cache stage h))) <$>
          simulateQ games.fsFreshImpl (P.walk input state stage h)
  | 0, _ => by simp [walk, fsProgramUpTo, fsHitUpTo]
  | stage + 1, h => by
    simp only [walk, simulateQ_bind, StateT.run_bind,
      run_simulateQ_fsOverwriteImpl_walk input state cache b stage (by omega), bind_map_left,
      map_bind]
    refine bind_congr fun w => ?_
    simp only [run_simulateQ_fsOverwriteImpl_liftM, simulateQ_fsFreshImpl_liftM, bind_map_left]
    refine bind_congr fun step => ?_
    simp only [simulateQ_HasQuery_query, simulateQ_pure, StateT.run_pure, map_pure]
    simp only [fsOverwriteImpl, fsFreshImpl, QueryImpl.add_apply_inr, StateT.run_mk,
      bind_map_left]
    refine bind_congr fun challenge => ?_
    rw [fsProgramUpTo_succ_update, fsHitUpTo_succ_update, Bool.or_assoc]

/-- Writing fresh challenges over the cache, the prover's run is its transcript against fresh
challenges, followed by writing the transcript over the cache. The flag records whether the
cache answered one of the transcript's queries. -/
theorem run_simulateQ_fsOverwriteImpl_fsSignTranscript (input : games.Statement) (secret : SK)
    (cache : games.fsSpec.QueryCache) (b : Bool) :
    (simulateQ games.fsOverwriteImpl (P.fsSignTranscript input secret)).run (cache, b) =
      (fun tr => (tr, (games.fsProgram input tr.1 tr.2 cache,
        b || games.fsHitUpTo input tr.1.messages tr.2 cache rounds le_rfl))) <$>
        P.honestTranscript input secret := by
  simp only [fsSignTranscript, honestTranscript, simulateQ_bind, StateT.run_bind,
    run_simulateQ_fsOverwriteImpl_liftM, simulateQ_fsFreshImpl_liftM, bind_map_left, map_bind]
  refine bind_congr fun state => ?_
  rw [run_simulateQ_fsOverwriteImpl_walk, bind_map_left]
  refine bind_congr fun w => ?_
  simp only [simulateQ_pure, StateT.run_pure, map_pure]
  rfl

attribute [local instance] fsSpec.sampleable in
/-- **A signing query, simulated.** Answer it from the random-oracle cache `cache` by running
the prover against the random oracle, or by drawing a transcript from `sim` and writing it over
the cache. If `sim` is within `ζ` of the prover's transcript against fresh challenges, and the
query of each round of that transcript is a fixed point with probability at most `β`, the two
answers, with the caches they leave, are within `ζ + rounds * β * cache.enncard`. -/
theorem measureETVDist_fsSign_le (input : games.Statement) (secret : SK)
    (sim : ProbComp (games.FSProof × ((round : Fin rounds) → games.Challenge round)))
    {ζ β : ℝ≥0∞}
    (hsim : letI : MeasurableSpace games.FSTranscript := ⊤;
      measureETVDist (P.honestTranscript input secret) sim ≤ ζ)
    (hpoint : ∀ (round : Fin rounds) (query : games.FSQuery),
      Pr{let tr ← P.honestTranscript input secret}[
        games.fsPoint input tr.1.messages tr.2 round = query] ≤ β)
    (cache : games.fsSpec.QueryCache) :
    letI : MeasurableSpace (games.FSProof × games.fsSpec.QueryCache) := ⊤;
    measureETVDist ((simulateQ games.fsSpec.romImpl (P.fsSign input secret)).run cache)
        ((fun tr => (tr.1, games.fsProgram input tr.1 tr.2 cache)) <$> sim) ≤
      ζ + rounds * β * cache.enncard := by
  let : MeasurableSpace (games.FSProof × games.fsSpec.QueryCache) := ⊤
  let : MeasurableSpace games.FSTranscript := ⊤
  let : MeasurableSpace ((games.FSProof × ((round : Fin rounds) → games.Challenge round)) ×
    games.fsSpec.QueryCache × Bool) := ⊤
  set f : (games.FSProof × ((round : Fin rounds) → games.Challenge round)) ×
      games.fsSpec.QueryCache × Bool → games.FSProof × games.fsSpec.QueryCache :=
    fun z => (z.1.1, z.2.1)
  have hreal : (simulateQ games.fsSpec.romImpl (P.fsSign input secret)).run cache =
      f <$> (simulateQ games.fsHitImpl (P.fsSignTranscript input secret)).run (cache, false) := by
    rw [fsSign, simulateQ_map, StateT.run_map, ← map_run_simulateQ_fsHitImpl games _ cache false,
      Functor.map_map]
    rfl
  have hfresh : (fun tr => (tr.1, games.fsProgram input tr.1 tr.2 cache)) <$>
      P.honestTranscript input secret =
      f <$> (simulateQ games.fsOverwriteImpl (P.fsSignTranscript input secret)).run
        (cache, false) := by
    rw [run_simulateQ_fsOverwriteImpl_fsSignTranscript, Functor.map_map]
  have hbad : Pr{let z ← (simulateQ games.fsOverwriteImpl
      (P.fsSignTranscript input secret)).run (cache, false)}[z.2.2 = true] ≤
        rounds * β * cache.enncard := by
    rw [run_simulateQ_fsOverwriteImpl_fsSignTranscript, prEvent_map]
    simp only [Bool.false_or, fsHitUpTo_eq_true_iff]
    refine (prEvent_mono_of_support _ _ (fun tr => ∃ round : Fin rounds,
      (cache (games.fsPoint input tr.1.messages tr.2 round)).isSome) fun _ _ h => ?_).trans ?_
    · obtain ⟨round, -, h⟩ := h
      exact ⟨round, h⟩
    refine (prEvent_exists_le_card_mul (ε := β * cache.enncard) _ _ fun round => ?_).trans ?_
    · refine (prEvent_mono_of_support _ _ (fun tr => ∃ e ∈ cache.toSet,
        e.1 = games.fsPoint input tr.1.messages tr.2 round) fun tr _ h => ?_).trans ?_
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
        exact ⟨⟨_, v⟩, hv, rfl⟩
      · exact prEvent_exists_mem_le_encard_mul _ _ _ fun e _ => by
          simpa only [eq_comm] using hpoint round e.1
    · rw [Fintype.card_fin, mul_assoc]
  calc _ = measureETVDist (f <$> (simulateQ games.fsHitImpl
          (P.fsSignTranscript input secret)).run (cache, false))
        ((fun tr => (tr.1, games.fsProgram input tr.1 tr.2 cache)) <$> sim) := by rw [hreal]
    _ ≤ measureETVDist (f <$> (simulateQ games.fsHitImpl
          (P.fsSignTranscript input secret)).run (cache, false))
          ((fun tr => (tr.1, games.fsProgram input tr.1 tr.2 cache)) <$>
            P.honestTranscript input secret) +
        measureETVDist ((fun tr => (tr.1, games.fsProgram input tr.1 tr.2 cache)) <$>
            P.honestTranscript input secret)
          ((fun tr => (tr.1, games.fsProgram input tr.1 tr.2 cache)) <$> sim) :=
      measureETVDist_triangle _ _ _
    _ ≤ rounds * β * cache.enncard + ζ := by
      refine add_le_add ?_ ((measureETVDist_map_le _ _ _ Measurable.of_discrete).trans hsim)
      rw [hfresh, measureETVDist_comm]
      refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans
        ((OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_prEvent_bad _ _
          (fun s => s.2 = true) ?_ ?_ ?_ _ _).trans hbad)
      · rintro (n | query) ⟨c, b⟩ hb q
        · rfl
        · simp only [Bool.not_eq_true] at hb
          subst hb
          rcases hc : c query with _ | v
          · simp [fsOverwriteImpl, fsHitImpl, hc]
          · simp only [fsOverwriteImpl, fsHitImpl, QueryImpl.add_apply_inr, StateT.run_mk, hc]
            simp
      · rintro (n | query) ⟨c, b⟩ hb z hz
        · simp only [fsOverwriteImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply_run,
            support_map] at hz
          obtain ⟨_, -, rfl⟩ := hz
          exact hb
        · simp only [fsOverwriteImpl, QueryImpl.add_apply_inr, StateT.run_mk, support_map] at hz
          obtain ⟨_, -, rfl⟩ := hz
          simp only at hb
          simp [hb]
      · rintro (n | query) ⟨c, b⟩ hb z hz
        · simp only [fsHitImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply_run,
            support_map] at hz
          obtain ⟨_, -, rfl⟩ := hz
          exact hb
        · simp only [fsHitImpl, QueryImpl.add_apply_inr, StateT.run_mk] at hz
          rcases hc : c query with _ | v <;> simp only [hc, support_map, support_pure,
            Set.mem_singleton_iff, Set.mem_image] at hz
          · obtain ⟨_, -, rfl⟩ := hz
            exact hb
          · subst hz
            rfl
    _ = ζ + rounds * β * cache.enncard := add_comm _ _

end FSProver

end handlers

end RoundByRound.KnowledgeExtractionFamily
