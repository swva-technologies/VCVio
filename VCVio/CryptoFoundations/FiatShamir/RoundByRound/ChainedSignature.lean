/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Hall
-/

module

public import VCVio.CryptoFoundations.FiatShamir.RoundByRound.Chained
public import VCVio.CryptoFoundations.FiatShamir.RoundByRound.Signature
public import VCVio.CryptoFoundations.SignatureAlg.RomWork
public import VCVio.OracleComp.QueryTracking.QueryBound.Weighted
public import VCVio.OracleComp.QueryTracking.SubSpec

/-!
# Multi-round Fiat–Shamir signatures with chained hashing

`fsChainSignatureAlg` is the signature scheme of `fsSignatureAlg` with chained hashing: the
prover's walk `FSProver.chainWalk` and the verifier `fsChainVerify` derive each challenge from
the chained oracle `chainSpec`, at the round, the previous challenge (the statement, for the first
round) and the round's message. This file bounds its chosen-message unforgeability by that of
`fsSignatureAlg`, for a named translated adversary, plus a collision term.
-/

public section

open OracleComp OracleSpec OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace RoundByRound.KnowledgeExtractionFamily

variable {rounds : ℕ} {games : KnowledgeExtractionFamily rounds}

attribute [local instance] chainSpec.sampleable fsSpec.sampleable

/-! ## The prover against the chained oracle -/

namespace FSProver

variable {SK : Type} (P : games.FSProver SK)
variable [∀ round, Inhabited (games.Message round)] [∀ round, Inhabited (games.Challenge round)]

/-- The prover's first `stage` rounds against the chained oracle, from the state `state`: each
round's challenge is the chained oracle's answer at the round, the key so far and the round's
message. It returns the state, the messages, the challenges (with default entries at the later
rounds) and the key for the next round. -/
@[expose] def chainWalk (input : games.Statement) (state : P.State) :
    (stage : ℕ) → stage ≤ rounds →
      OracleComp (unifSpec + games.chainSpec)
        (P.State × ((round : Fin rounds) → games.Message round) ×
          ((round : Fin rounds) → games.Challenge round) × games.ChainKey)
  | 0, _ => pure (state, default, default, .inl input)
  | stage + 1, h => do
      let w ← chainWalk input state stage (by omega)
      let context := games.fsContext input w.2.1 w.2.2.1 stage (by omega)
      let step ← (liftM (P.next ⟨stage, by omega⟩ w.1 context) :
        OracleComp (unifSpec + games.chainSpec) _)
      let challenge ← query (spec := unifSpec + games.chainSpec)
        (Sum.inr ⟨⟨stage, by omega⟩, w.2.2.2, step.1⟩)
      return (step.2, Function.update w.2.1 ⟨stage, by omega⟩ step.1,
        Function.update w.2.2.1 ⟨stage, by omega⟩ challenge, .inr ⟨⟨stage, by omega⟩, challenge⟩)

/-- The prover's run against the chained oracle: the proof, with the challenges of its rounds. -/
@[expose] def fsChainSignTranscript (input : games.Statement) (secret : SK) :
    OracleComp (unifSpec + games.chainSpec)
      (games.FSProof × ((round : Fin rounds) → games.Challenge round)) := do
  let state ← (liftM (P.start input secret) : OracleComp (unifSpec + games.chainSpec) _)
  let w ← P.chainWalk input state rounds le_rfl
  let final ← (liftM (P.finish w.1 (games.fsContext input w.2.1 w.2.2.1 rounds le_rfl)) :
    OracleComp (unifSpec + games.chainSpec) _)
  return (⟨w.2.1, final⟩, w.2.2.1)

/-- The Fiat–Shamir proof of the prover with chained hashing. -/
@[expose] def fsChainSign (input : games.Statement) (secret : SK) :
    OracleComp (unifSpec + games.chainSpec) games.FSProof :=
  Prod.fst <$> P.fsChainSignTranscript input secret

end FSProver

/-- The Fiat–Shamir verifier with chained hashing. -/
@[expose] def fsChainVerify [∀ context message, Decidable (games.rejects context message)]
    (input : games.Statement) (proof : games.FSProof) :
    OracleComp (unifSpec + games.chainSpec) Bool :=
  Prod.fst <$> games.fsChainVerifyTrace input proof

variable {SK PK Msg : Type}

/-- The multi-round Fiat–Shamir signature scheme of the prover `P` with chained hashing. -/
@[expose] def fsChainSignatureAlg [∀ round, Inhabited (games.Message round)]
    [∀ round, Inhabited (games.Challenge round)]
    [∀ context message, Decidable (games.rejects context message)]
    (P : games.FSProver SK) (keygen : ProbComp (PK × SK))
    (statement : PK → Msg → games.Statement) :
    SignatureAlg (OracleComp (unifSpec + games.chainSpec)) Msg PK SK games.FSProof where
  keygen := liftM keygen
  sign pk sk msg := P.fsChainSign (statement pk msg) sk
  verify pk msg proof := games.fsChainVerify (statement pk msg) proof

/-! ## The translator's view of a transcript -/

variable (games) in
/-- The key of the round after the first `stage` rounds of a transcript: the statement, or the
last challenge. -/
@[expose] def chainKeyAt (input : games.Statement)
    (challenges : (round : Fin rounds) → games.Challenge round) :
    (stage : ℕ) → stage ≤ rounds → games.ChainKey
  | 0, _ => .inl input
  | stage + 1, h => .inr ⟨⟨stage, by omega⟩, challenges ⟨stage, by omega⟩⟩

variable (games) in
/-- The translator's table entries for the first `stage` rounds of a transcript, newest first:
each challenge with the context it extends to. -/
@[expose] def chainEntries (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round) :
    (stage : ℕ) → stage ≤ rounds → games.ChainTable
  | 0, _ => []
  | stage + 1, h => (.inr ⟨⟨stage, by omega⟩, challenges ⟨stage, by omega⟩⟩,
      ⟨⟨stage + 1, by omega⟩, games.fsContext input messages challenges (stage + 1) h⟩) ::
        chainEntries input messages challenges stage (by omega)

variable (games) in
/-- The challenges of the first `stage` rounds of a proof's messages, read from the prefix
oracle at the rounds' queries. -/
@[expose] def fsChallenges [∀ round, Inhabited (games.Challenge round)]
    (input : games.Statement) (messages : (round : Fin rounds) → games.Message round) :
    (stage : ℕ) → stage ≤ rounds →
      OracleComp (unifSpec + games.fsSpec) ((round : Fin rounds) → games.Challenge round)
  | 0, _ => pure default
  | stage + 1, h => do
      let challenges ← fsChallenges input messages stage (by omega)
      let challenge ← query (spec := unifSpec + games.fsSpec)
        (Sum.inr (games.fsPoint input messages challenges ⟨stage, by omega⟩))
      return Function.update challenges ⟨stage, by omega⟩ challenge

/-! ## Transcripts that agree below a stage -/

/-- The context after the first `stage` rounds depends only on the messages and challenges of
those rounds. -/
theorem fsContext_congr (input : games.Statement)
    {messages messages' : (round : Fin rounds) → games.Message round}
    {challenges challenges' : (round : Fin rounds) → games.Challenge round} :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      (∀ round : Fin rounds, round.val < stage →
        messages round = messages' round ∧ challenges round = challenges' round) →
      games.fsContext input messages challenges stage h =
        games.fsContext input messages' challenges' stage h
  | 0, _, _ => rfl
  | stage + 1, h, hagree => by
    obtain ⟨hm, hc⟩ := hagree ⟨stage, by omega⟩ (by simp)
    simp only [fsContext, hm, hc,
      fsContext_congr input stage (by omega) fun round hr => hagree round (by omega)]

/-- The table entries of the first `stage` rounds depend only on the messages and challenges of
those rounds. -/
theorem chainEntries_congr (input : games.Statement)
    {messages messages' : (round : Fin rounds) → games.Message round}
    {challenges challenges' : (round : Fin rounds) → games.Challenge round} :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      (∀ round : Fin rounds, round.val < stage →
        messages round = messages' round ∧ challenges round = challenges' round) →
      games.chainEntries input messages challenges stage h =
        games.chainEntries input messages' challenges' stage h
  | 0, _, _ => rfl
  | stage + 1, h, hagree => by
    simp only [chainEntries, (hagree ⟨stage, by omega⟩ (by simp)).2,
      fsContext_congr input (stage + 1) h hagree,
      chainEntries_congr input stage (by omega) fun round hr => hagree round (by omega)]

/-! ## The prover's walk through the translator -/

section walk

variable [DecidableEq games.ChainKey]

variable [DecidableEq games.ChainQuery] in
/-- The translator forwards uniform sampling. -/
theorem run_simulateQ_chainTranslate_liftM {α : Type} (oa : ProbComp α)
    (s : games.ChainTable × games.chainSpec.QueryCache) :
    (simulateQ games.chainTranslate (liftM oa : OracleComp (unifSpec + games.chainSpec) α)).run s =
      (·, s) <$> (liftM oa : OracleComp (unifSpec + games.fsSpec) α) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    have hq : (liftM (liftM (OracleSpec.query t) : OracleComp unifSpec _) :
        OracleComp (unifSpec + games.chainSpec) _) =
          query (spec := unifSpec + games.chainSpec) (.inl t) := rfl
    have hq' : (liftM (liftM (OracleSpec.query t) : OracleComp unifSpec _) :
        OracleComp (unifSpec + games.fsSpec) _) =
          query (spec := unifSpec + games.fsSpec) (.inl t) := rfl
    simp only [liftM_bind, simulateQ_bind, StateT.run_bind, hq, hq', simulateQ_HasQuery_query,
      chainTranslate_apply, StateT.run_mk, bind_map_left, ih, map_bind]
    rfl

/-- After the first `stage` rounds, the round's key stands for the round's context, in the table
extended by the entries of those rounds. -/
theorem chainContext_chainKeyAt (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round) (table : games.ChainTable) :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      games.chainContext (games.chainEntries input messages challenges stage h ++ table)
          (games.chainKeyAt input challenges stage h) =
        some ⟨⟨stage, by omega⟩, games.fsContext input messages challenges stage h⟩
  | 0, _ => by simp [chainContext, chainKeyAt, fsContext]
  | stage + 1, h => by simp [chainContext, chainKeyAt, chainEntries]

variable [DecidableEq games.ChainQuery] [DecidableEq games.FSQuery]
variable [∀ round, Inhabited (games.Message round)] [∀ round, Inhabited (games.Challenge round)]
variable {SK : Type} (P : games.FSProver SK)

/-- **The prover's walk against the chained oracle, through the translator, is its walk against
the prefix oracle**: every key it queries stands for the context before its round, so each query
is forwarded, and the table gains the walk's entries. -/
theorem run_simulateQ_chainWalk (input : games.Statement) (state : P.State) :
    ∀ (stage : ℕ) (h : stage ≤ rounds) (table : games.ChainTable)
      (own : games.chainSpec.QueryCache) (cache : games.fsSpec.QueryCache),
      (simulateQ games.fsSpec.romImpl ((simulateQ games.chainTranslate
          (P.chainWalk input state stage h)).run (table, own))).run cache =
        (fun z => (((z.1.1, z.1.2.1, z.1.2.2, games.chainKeyAt input z.1.2.2 stage h),
            (games.chainEntries input z.1.2.1 z.1.2.2 stage h ++ table, own)), z.2)) <$>
          (simulateQ games.fsSpec.romImpl (P.walk input state stage h)).run cache
  | 0, _, table, own, cache => by
    simp [FSProver.chainWalk, FSProver.walk, chainKeyAt, chainEntries]
  | stage + 1, h, table, own, cache => by
    simp only [FSProver.chainWalk, FSProver.walk, simulateQ_bind, StateT.run_bind,
      run_simulateQ_chainWalk input state stage (by omega) table own cache, map_bind,
      bind_map_left]
    refine bind_congr fun z => ?_
    obtain ⟨⟨st, m, c⟩, cache'⟩ := z
    have hpoint : ∀ message : games.Message ⟨stage, by omega⟩,
        games.chainPoint (games.chainEntries input m c stage (by omega) ++ table)
        (⟨⟨stage, by omega⟩, (games.chainKeyAt input c stage (by omega), message)⟩ :
          games.ChainQuery) =
          some (games.fsContext input m c stage (by omega)) := fun message =>
      (games.chainPoint_eq_some_iff _ _ _).2 (chainContext_chainKeyAt input m c table stage _)
    simp only [run_simulateQ_chainTranslate_liftM, simulateQ_map, StateT.run_map, bind_map_left,
      OracleSpec.simulateQ_romImpl_liftM_run, simulateQ_HasQuery_query, chainTranslate_apply,
      StateT.run_mk, hpoint]
    refine bind_congr fun step => bind_congr fun a => ?_
    have hagree : ∀ round : Fin rounds, round.val < stage →
        Function.update m ⟨stage, by omega⟩ step.1 round = m round ∧
          Function.update c ⟨stage, by omega⟩ a.1 round = c round := fun round hr => by
      have hne : round ≠ ⟨stage, by omega⟩ := fun he => by rw [he] at hr; simp at hr
      exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩
    have hentries : games.chainEntries input (Function.update m ⟨stage, by omega⟩ step.1)
        (Function.update c ⟨stage, by omega⟩ a.1) (stage + 1) h =
          (Sum.inr (⟨⟨stage, by omega⟩, a.1⟩ : Σ round : Fin rounds, games.Challenge round),
            (⟨(⟨stage, by omega⟩ : Fin rounds).succ, games.extend ⟨stage, by omega⟩
              (games.fsContext input m c stage (by omega)) step.1 a.1⟩ :
                Σ stage : Fin (rounds + 1), games.Context stage)) ::
            games.chainEntries input m c stage (by omega) := by
      simp only [chainEntries, fsContext, Function.update_self,
        fsContext_congr input stage (by omega) hagree,
        chainEntries_congr input stage (by omega) hagree]
      rfl
    simp [hentries, chainKeyAt]

omit [DecidableEq games.ChainKey] [DecidableEq games.ChainQuery]
  [∀ round, Inhabited (games.Message round)] [∀ round, Inhabited (games.Challenge round)] in
/-- A random-oracle query caches its answer and keeps every earlier entry. -/
theorem cache_of_mem_support_romImpl_run {query : games.FSQuery}
    {cache cache' : games.fsSpec.QueryCache}
    {challenge : games.Challenge query.1}
    (hmem : (challenge, cache') ∈ support ((games.fsSpec.romImpl (.inr query)).run cache)) :
    cache' query = some challenge ∧ cache ≤ cache' := by
  rw [OracleSpec.romImpl_apply_inr, randomOracle.run_eq] at hmem
  rcases hc : cache query with _ | u
  · rw [hc, mem_support_bind_iff] at hmem
    obtain ⟨v, _, hv⟩ := hmem
    rw [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    refine ⟨by simp, fun t w ht => ?_⟩
    by_cases htq : t = query
    · subst htq; simp [hc] at ht
    · rwa [QueryCache.cacheQuery_of_ne _ _ htq]
  · rw [hc, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact ⟨hc, le_rfl⟩

omit [DecidableEq games.ChainKey] [DecidableEq games.ChainQuery] in
/-- After the prover's first `stage` rounds against the random oracle, the oracle's cache holds
each of those rounds' challenges at the round's query. -/
theorem cache_fsPoint_of_mem_support_walk (input : games.Statement) (state : P.State) :
    ∀ (stage : ℕ) (h : stage ≤ rounds) (cache : games.fsSpec.QueryCache) z,
      z ∈ support ((simulateQ games.fsSpec.romImpl (P.walk input state stage h)).run cache) →
      ∀ round : Fin rounds, round.val < stage →
        z.2 (games.fsPoint input z.1.2.1 z.1.2.2 round) = some (z.1.2.2 round)
  | 0, _, _, _, _, round, hr => absurd hr (Nat.not_lt_zero _)
  | stage + 1, h, cache, z, hz, round, hr => by
    simp only [FSProver.walk, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
      OracleSpec.simulateQ_romImpl_liftM_run, support_map, Set.mem_image,
      simulateQ_HasQuery_query, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨⟨⟨st, m, c⟩, cache₁⟩, hw, _, ⟨step, -, rfl⟩, ⟨u, cache₂⟩, hq, rfl⟩ := hz
    obtain ⟨hcached, hle⟩ := cache_of_mem_support_romImpl_run hq
    have hagree : ∀ round : Fin rounds, round.val < stage →
        Function.update m ⟨stage, by omega⟩ step.1 round = m round ∧
          Function.update c ⟨stage, by omega⟩ u round = c round := fun round hr => by
      have hne : round ≠ ⟨stage, by omega⟩ := fun he => by rw [he] at hr; simp at hr
      exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | heq
    · have hih := cache_fsPoint_of_mem_support_walk input state stage (by omega) cache _ hw
        round hlt
      dsimp only [fsPoint] at hih ⊢
      rw [fsContext_congr input round.val round.isLt.le fun r hr' => hagree r (by omega),
        (hagree round hlt).1, (hagree round hlt).2]
      exact hle hih
    · obtain ⟨r, hrr⟩ := round
      dsimp only at heq
      subst heq
      dsimp only [fsPoint]
      rw [fsContext_congr input r (by omega) hagree, Function.update_self, Function.update_self]
      exact hcached

omit [DecidableEq games.ChainKey] [DecidableEq games.ChainQuery]
  [∀ round, Inhabited (games.Message round)] in
/-- Reading the challenges of the first `stage` rounds from a cache that holds them at their
rounds' queries returns them, with default entries at the later rounds, and leaves the cache
unchanged. -/
theorem run_simulateQ_fsChallenges (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round)
    (cache : games.fsSpec.QueryCache) :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      (∀ round : Fin rounds, round.val < stage →
        cache (games.fsPoint input messages challenges round) = some (challenges round)) →
      (simulateQ games.fsSpec.romImpl (games.fsChallenges input messages stage h)).run cache =
        pure (fun round => if round.val < stage then challenges round else default, cache)
  | 0, _, _ => by simp [fsChallenges]
  | stage + 1, h, hcached => by
    have hagree : ∀ round : Fin rounds, round.val < stage →
        messages round = messages round ∧
          (if round.val < stage then challenges round else default) = challenges round :=
      fun round hr => ⟨rfl, ite_eq_left hr⟩
    have hq := hcached ⟨stage, by omega⟩ (by simp)
    dsimp only [fsPoint] at hq
    rw [← fsContext_congr input stage (by omega) hagree] at hq
    simp only [fsChallenges, simulateQ_bind, StateT.run_bind,
      run_simulateQ_fsChallenges input messages challenges cache stage (by omega)
        fun round hr => hcached round (by omega), pure_bind, simulateQ_HasQuery_query,
      OracleSpec.romImpl_apply_inr, randomOracle.run_eq, fsPoint, hq, simulateQ_pure,
      StateT.run_pure]
    congr 2
    funext round
    by_cases hr : round = ⟨stage, by omega⟩
    · subst hr
      simp
    · have hval : round.val ≠ stage := fun he => hr (Fin.ext he)
      rw [Function.update_of_ne hr]
      by_cases hlt : round.val < stage
      · simp [hlt, show round.val < stage + 1 by omega]
      · simp [hlt, show ¬ round.val < stage + 1 by omega]

omit [DecidableEq games.ChainKey] [DecidableEq games.ChainQuery] in
/-- After the prover's run against the random oracle, the oracle's cache holds each challenge of
the transcript at its round's query. -/
theorem cache_fsPoint_of_mem_support_fsSignTranscript (input : games.Statement) (secret : SK)
    (cache : games.fsSpec.QueryCache) z
    (hz : z ∈ support ((simulateQ games.fsSpec.romImpl (P.fsSignTranscript input secret)).run
      cache)) (round : Fin rounds) :
    z.2 (games.fsPoint input z.1.1.messages z.1.2 round) = some (z.1.2 round) := by
  simp only [FSProver.fsSignTranscript, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    OracleSpec.simulateQ_romImpl_liftM_run, support_map, Set.mem_image, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, ⟨_, -, rfl⟩, w, hw, _, ⟨_, -, rfl⟩, rfl⟩ := hz
  exact cache_fsPoint_of_mem_support_walk P input _ rounds le_rfl _ w hw round round.isLt

/-- **The prover's run against the chained oracle, through the translator, is its run against the
prefix oracle**, with the table extended by the transcript's entries. -/
theorem run_simulateQ_fsChainSignTranscript (input : games.Statement) (secret : SK)
    (table : games.ChainTable) (own : games.chainSpec.QueryCache)
    (cache : games.fsSpec.QueryCache) :
    (simulateQ games.fsSpec.romImpl ((simulateQ games.chainTranslate
        (P.fsChainSignTranscript input secret)).run (table, own))).run cache =
      (fun z => ((z.1, (games.chainEntries input z.1.1.messages z.1.2 rounds le_rfl ++ table,
          own)), z.2)) <$>
        (simulateQ games.fsSpec.romImpl (P.fsSignTranscript input secret)).run cache := by
  simp only [FSProver.fsChainSignTranscript, FSProver.fsSignTranscript, simulateQ_bind,
    StateT.run_bind, run_simulateQ_chainTranslate_liftM, bind_map_left,
    OracleSpec.simulateQ_romImpl_liftM_run, run_simulateQ_chainWalk, map_bind, simulateQ_pure,
    StateT.run_pure, map_pure]

omit [DecidableEq games.ChainKey] [DecidableEq games.ChainQuery] in
/-- Signing and then reading the proof's challenges back from the random oracle is the prover's
run: the challenges read back are the transcript's. -/
theorem bind_run_simulateQ_fsSign_fsChallenges {β : Type} (input : games.Statement)
    (secret : SK) (cache : games.fsSpec.QueryCache)
    (next : games.FSProof → ((round : Fin rounds) → games.Challenge round) →
      games.fsSpec.QueryCache → ProbComp β) :
    ((simulateQ games.fsSpec.romImpl (P.fsSign input secret)).run cache >>= fun p =>
        (simulateQ games.fsSpec.romImpl
          (games.fsChallenges input p.1.messages rounds le_rfl)).run p.2 >>= fun q =>
            next p.1 q.1 q.2) =
      (simulateQ games.fsSpec.romImpl (P.fsSignTranscript input secret)).run cache >>= fun z =>
        next z.1.1 z.1.2 z.2 := by
  simp only [FSProver.fsSign, simulateQ_map, StateT.run_map, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  rw [run_simulateQ_fsChallenges input z.1.1.messages z.1.2 z.2 rounds le_rfl
    fun round _ => cache_fsPoint_of_mem_support_fsSignTranscript P input secret cache z hz round]
  simp only [Fin.is_lt, ↓reduceIte, pure_bind]

end walk

/-! ## Query counts -/

section bounds

variable [∀ round, Inhabited (games.Message round)] [∀ round, Inhabited (games.Challenge round)]

/-- The prover's first `stage` rounds against the chained oracle make `stage` chained queries. -/
theorem isQueryBoundP_chainWalk {SK : Type} (P : games.FSProver SK) (input : games.Statement)
    (state : P.State) :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      IsQueryBoundP (P.chainWalk input state stage h) (fun t => t.isRight = true) stage
  | 0, _ => by simp [FSProver.chainWalk]
  | stage + 1, h => by
    simp only [FSProver.chainWalk]
    refine isQueryBoundP_bind (isQueryBoundP_chainWalk P input state stage (by omega))
      fun _ _ => ?_
    refine isQueryBoundP_bind (n := 0) (m := 1)
      ((isQueryBoundP_liftM_isRight (hs := games.chainSpec) _)) fun _ _ => ?_
    exact isQueryBoundP_bind (n := 1) (m := 0)
      ((isQueryBoundP_query_iff _ (Sum.inr _) 1).2 fun _ => Nat.one_pos) fun _ _ => by simp

/-- Signing against the chained oracle makes `rounds` chained queries. -/
theorem isQueryBoundP_fsChainSign {SK : Type} (P : games.FSProver SK) (input : games.Statement)
    (secret : SK) :
    IsQueryBoundP (P.fsChainSign input secret) (fun t => t.isRight = true) rounds := by
  simp only [FSProver.fsChainSign, FSProver.fsChainSignTranscript, isQueryBoundP_map_iff]
  have h := isQueryBoundP_bind (n := 0) (m := rounds)
    ((isQueryBoundP_liftM_isRight (hs := games.chainSpec) (P.start input secret))) fun state _ =>
      isQueryBoundP_bind (n := rounds) (m := 0)
        (isQueryBoundP_chainWalk P input state rounds le_rfl) fun w _ =>
          isQueryBoundP_bind (n := 0) (m := 0)
            ((isQueryBoundP_liftM_isRight (hs := games.chainSpec)
              (P.finish w.1 (games.fsContext input w.2.1 w.2.2.1 rounds le_rfl))))
            fun final _ => (isQueryBoundP_pure (spec := unifSpec + games.chainSpec)
              (p := fun t => t.isRight = true) ((⟨w.2.1, final⟩ : games.FSProof), w.2.2.1) 0)
  simpa using h

omit [∀ round, Inhabited (games.Message round)] in
variable (games) in
/-- Reading the challenges of `stage` rounds makes `stage` prefix queries. -/
theorem isQueryBoundP_fsChallenges (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round) :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      IsQueryBoundP (games.fsChallenges input messages stage h) (fun t => t.isRight = true) stage
  | 0, _ => by simp [fsChallenges]
  | stage + 1, h => by
    simp only [fsChallenges]
    refine isQueryBoundP_bind (isQueryBoundP_fsChallenges input messages stage (by omega))
      fun _ _ => ?_
    exact isQueryBoundP_bind (n := 1) (m := 0)
      ((isQueryBoundP_query_iff _ (Sum.inr _) 1).2 fun _ => Nat.one_pos) fun _ _ => by simp

end bounds

/-! ## The chosen-message game through the translator -/

section cma

variable [DecidableEq games.ChainKey] [DecidableEq games.ChainQuery]
variable [∀ round, Inhabited (games.Challenge round)]

/-- The translator of a chosen-message adversary against the chained scheme into one against the
prefix scheme. Uniform sampling and chained queries go through `chainTranslate`. A signing query
is forwarded to the prefix signing oracle; the proof's challenges are then read from the prefix
oracle, and the table gains the proof's entries, so that the adversary's later chained queries
continue the proof's chain. -/
@[expose, simps] def chainCmaTranslate (statement : PK → Msg → games.Statement) (pk : PK) :
    QueryImpl ((unifSpec + games.chainSpec) + (Msg →ₒ games.FSProof))
      (StateT (games.ChainTable × games.chainSpec.QueryCache)
        (OracleComp ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)))) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun s => liftM ((games.chainTranslate t).run s)
    | .inr msg => StateT.mk fun s => do
        let proof ← query (spec := (unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)) (.inr msg)
        let challenges ← (liftM (games.fsChallenges (statement pk msg) proof.messages rounds
          le_rfl) : OracleComp ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)) _)
        return (proof, (games.chainEntries (statement pk msg) proof.messages challenges rounds
          le_rfl ++ s.1, s.2))⟩

variable [∀ round, Inhabited (games.Message round)]
variable [∀ context message, Decidable (games.rejects context message)]

/-- **The translated chosen-message adversary**: the adversary against the chained scheme, run
against the prefix scheme's oracles through `chainCmaTranslate`, from the empty table and
cache. -/
@[expose] def chainCmaAdversary (P : games.FSProver SK) (keygen : ProbComp (PK × SK))
    (statement : PK → Msg → games.Statement)
    (adv : SignatureAlg.UnforgeableAdversary (games.fsChainSignatureAlg P keygen statement)) :
    SignatureAlg.UnforgeableAdversary (games.fsSignatureAlg P keygen statement) :=
  ⟨fun pk => Prod.fst <$> (simulateQ (games.chainCmaTranslate statement pk) (adv.main pk)).run
    ([], ∅)⟩

/-- The translated adversary makes as many signing queries as the adversary, and at most
`qH + qS * rounds` prefix queries: its own chained queries, and the challenges of each proof it
is given. -/
theorem fsCmaQueryBound_chainCmaAdversary (P : games.FSProver SK) (keygen : ProbComp (PK × SK))
    (statement : PK → Msg → games.Statement)
    (adv : SignatureAlg.UnforgeableAdversary (games.fsChainSignatureAlg P keygen statement))
    {qS qH : ℕ}
    (hH : ∀ pk, (adv.main pk).IsQueryBoundP
      (SignatureAlg.IsHashQuery (hs := games.chainSpec) (M := Msg) (S := games.FSProof)) qH)
    (hS : ∀ pk, (adv.main pk).IsQueryBoundP
      (SignatureAlg.IsSignQuery (hs := games.chainSpec) (M := Msg) (S := games.FSProof)) qS)
    (pk : PK) :
    fsCmaQueryBound ((games.chainCmaAdversary P keygen statement adv).main pk) qS
      (qH + qS * rounds) := by
  -- Lifting a computation to the left of the signing oracle keeps its query bound.
  have hlift : ∀ {β : Type} {p : ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)).Domain →
      Prop} [DecidablePred p] {oa : OracleComp (unifSpec + games.fsSpec) β} {n : ℕ},
      oa.IsQueryBoundP (fun t => p (.inl t)) n →
        IsQueryBoundP (liftM oa : OracleComp ((unifSpec + games.fsSpec) +
          (Msg →ₒ games.FSProof)) β) p n :=
    fun h => IsQueryBoundP.liftComp_subSpec (fun _ => Iff.rfl) h
  -- A computation makes no query of a predicate that holds nowhere.
  have hnone : ∀ {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p] {β : Type}
      (oa : OracleComp spec β), (∀ t, ¬ p t) → oa.IsQueryBoundP p 0 := fun oa hp =>
    (isQueryBoundP_congr_pred fun _ => not_not).1
      ((isQueryBoundP_zero_iff oa _).2 (allQueriesSatisfy_of_forall hp oa))
  -- The prefix queries of one step of the translator.
  have hhash : ∀ t s, IsQueryBoundP ((games.chainCmaTranslate statement pk t).run s)
      (· matches .inl (.inr _))
      (match t with | .inl (.inl _) => 0 | .inl (.inr _) => 1 | .inr _ => rounds) := by
    rintro ((n | query) | msg) s
    · refine hlift ?_
      simp only [chainTranslate_apply, StateT.run_mk, isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ (Sum.inl n) 0).2 fun h => by simp at h
    · refine hlift ?_
      simp only [chainTranslate_apply, StateT.run_mk]
      rcases games.chainPoint s.1 query with _ | context
      · rcases s.2 query with _ | challenge
        · simp only [isQueryBoundP_map_iff]
          exact ((isQueryBoundP_congr_pred fun t => by cases t <;> simp).1
            (isQueryBoundP_liftM_isRight (hs := games.fsSpec) _)).mono (Nat.zero_le _)
        · simp
      · simp only [isQueryBoundP_map_iff]
        exact (isQueryBoundP_query_iff _ (Sum.inr _) 1).2 fun _ => Nat.one_pos
    · simp only [chainCmaTranslate_apply, StateT.run_mk]
      refine (isQueryBoundP_bind (n := 0) (m := rounds) ?_ fun proof _ => ?_).mono
        (by simp)
      · exact (isQueryBoundP_query_iff _ _ 0).2 fun h => (Bool.false_ne_true h).elim
      refine (isQueryBoundP_bind (n := rounds) (m := 0) (hlift ?_)
        fun _ _ => by simp).mono (by simp)
      exact (isQueryBoundP_congr_pred fun t => by cases t <;> simp).1
        (games.isQueryBoundP_fsChallenges _ proof.messages rounds le_rfl)
  have hsign : ∀ t s, IsQueryBoundP ((games.chainCmaTranslate statement pk t).run s)
      (· matches .inr _) (if SignatureAlg.IsSignQuery (hs := games.chainSpec) (M := Msg)
        (S := games.FSProof) t then 1 else 0) := by
    rintro (t | msg) s
    · simp only [SignatureAlg.IsSignQuery, ↓reduceIte]
      exact hlift (hnone _ fun _ => by simp)
    · simp only [SignatureAlg.IsSignQuery, ↓reduceIte, chainCmaTranslate_apply, StateT.run_mk]
      refine isQueryBoundP_bind (n := 1) (m := 0)
        ((isQueryBoundP_query_iff _ (Sum.inr msg) 1).2 fun _ => Nat.one_pos) fun _ _ => ?_
      exact isQueryBoundP_bind (n := 0) (m := 0) (hlift (hnone _ fun _ => by simp))
        fun _ _ => by simp
  refine ⟨?_, ?_⟩
  · rw [chainCmaAdversary, isQueryBoundP_map_iff]
    exact (hS pk).simulateQ_run_StateT_of_step hsign _
  · rw [chainCmaAdversary, isQueryBoundP_map_iff]
    refine isQueryBoundP_run_simulateQ_of_isChargeBound hhash ?_ _
    have hc := isChargeBound_of_predicates (K := Bool)
      (fun b t => (b = true ∧ SignatureAlg.IsHashQuery (hs := games.chainSpec) (M := Msg)
        (S := games.FSProof) t) ∨ (b = false ∧ SignatureAlg.IsSignQuery (hs := games.chainSpec)
          (M := Msg) (S := games.FSProof) t))
      (fun b => if b then 1 else rounds) (fun b => if b then qH else qS) (oa := adv.main pk)
      fun b => by cases b <;> simpa using (by first | exact hH pk | exact hS pk)
    simp only [Fintype.sum_bool, ↓reduceIte, one_mul, Bool.false_eq_true, true_and, false_and,
      false_or] at hc
    refine (hc.mono_charge fun t => ?_).mono (by rw [Nat.mul_comm])
    rcases t with (n | t) | msg <;> simp [SignatureAlg.IsHashQuery, SignatureAlg.IsSignQuery]

variable [DecidableEq games.FSQuery]

/-- A signing query of the chained scheme, through the translator, is the prover's run against the
prefix oracle, logged, with the table extended by the transcript's entries. -/
theorem run_simulateQ_chainTranslate_signingOracle (P : games.FSProver SK)
    (keygen : ProbComp (PK × SK)) (statement : PK → Msg → games.Statement) (pk : PK) (sk : SK)
    (msg : Msg) (table : games.ChainTable) (own : games.chainSpec.QueryCache)
    (cache : games.fsSpec.QueryCache) :
    (simulateQ games.fsSpec.romImpl ((simulateQ games.chainTranslate
        ((games.fsChainSignatureAlg P keygen statement).signingOracle pk sk msg).run).run
          (table, own))).run cache =
      (fun z => (((z.1.1, [⟨msg, z.1.1⟩]), (games.chainEntries (statement pk msg)
          z.1.1.messages z.1.2 rounds le_rfl ++ table, own)), z.2)) <$>
        (simulateQ games.fsSpec.romImpl (P.fsSignTranscript (statement pk msg) sk)).run cache := by
  simp only [SignatureAlg.signingOracle, QueryImpl.run_withLogging_apply, fsChainSignatureAlg,
    FSProver.fsChainSign, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    bind_map_left, run_simulateQ_fsChainSignTranscript]
  rw [map_eq_bind_pure_comp]
  rfl

/-- A signing query of the adversary, through `chainCmaTranslate` and the prefix scheme's signing
oracle, is the prover's run against the prefix oracle, logged, with the table extended by the
transcript's entries. -/
theorem run_simulateQ_runWithSigningOracle_chainCmaTranslate (P : games.FSProver SK)
    (keygen : ProbComp (PK × SK)) (statement : PK → Msg → games.Statement) (pk : PK) (sk : SK)
    (msg : Msg) (table : games.ChainTable) (own : games.chainSpec.QueryCache)
    (cache : games.fsSpec.QueryCache) :
    (simulateQ games.fsSpec.romImpl ((games.fsSignatureAlg P keygen statement).runWithSigningOracle
        pk sk ((games.chainCmaTranslate statement pk (.inr msg)).run (table, own)))).run cache =
      (fun z => (((z.1.1, (games.chainEntries (statement pk msg) z.1.1.messages z.1.2 rounds
          le_rfl ++ table, own)), [⟨msg, z.1.1⟩]), z.2)) <$>
        (simulateQ games.fsSpec.romImpl (P.fsSignTranscript (statement pk msg) sk)).run cache := by
  have hlift := fun proof : games.FSProof => SignatureAlg.runWithSigningOracle_liftM
    (games.fsSignatureAlg P keygen statement) pk sk
    (games.fsChallenges (statement pk msg) proof.messages rounds le_rfl)
  simp only [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle, fsSignatureAlg]
    at hlift
  simp only [SignatureAlg.runWithSigningOracle, chainCmaTranslate_apply, StateT.run_mk,
    simulateQ_bind, WriterT.run_bind', SignatureAlg.signingOracle, fsSignatureAlg,
    simulateQ_HasQuery_query, hlift, simulateQ_pure, WriterT.run_pure', StateT.run_bind,
    StateT.run_pure, bind_map_left, map_bind, map_pure]
  erw [QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply]
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, pure_bind,
    bind_assoc, Prod.map_apply, id_eq, List.nil_append, List.empty_eq, List.append_nil]
  rw [bind_run_simulateQ_fsSign_fsChallenges P (statement pk msg) sk cache fun proof ch c =>
    pure (((proof, games.chainEntries (statement pk msg) proof.messages ch rounds le_rfl ++ table,
      own), [(⟨msg, proof⟩ : (t : Msg) × (Msg →ₒ games.FSProof).Range t)]), c),
    map_eq_bind_pure_comp]
  rfl

/-- **The chained chosen-message game through the translator is the prefix game of the translated
adversary**: run against the prefix random oracle, the chained scheme's signing-oracle run under
`chainTranslate` and the prefix scheme's signing-oracle run of the adversary under
`chainCmaTranslate` give the same output, signing log, table, translator cache and oracle
cache. -/
theorem run_simulateQ_chainCmaTranslate (P : games.FSProver SK) (keygen : ProbComp (PK × SK))
    (statement : PK → Msg → games.Statement) (pk : PK) (sk : SK) {α : Type}
    (oa : OracleComp ((unifSpec + games.chainSpec) + (Msg →ₒ games.FSProof)) α)
    (log : QueryLog (Msg →ₒ games.FSProof)) (table : games.ChainTable)
    (own : games.chainSpec.QueryCache) (cache : games.fsSpec.QueryCache) :
    (fun z => (z.1.1.1, log ++ z.1.1.2, z.1.2, z.2)) <$>
        (simulateQ games.fsSpec.romImpl ((simulateQ games.chainTranslate
          ((games.fsChainSignatureAlg P keygen statement).runWithSigningOracle pk sk oa)).run
            (table, own))).run cache =
      (fun z => (z.1.1.1, log ++ z.1.2, z.1.1.2, z.2)) <$>
        (simulateQ games.fsSpec.romImpl
          ((games.fsSignatureAlg P keygen statement).runWithSigningOracle pk sk
            ((simulateQ (games.chainCmaTranslate statement pk) oa).run (table, own)))).run
              cache := by
  induction oa using OracleComp.inductionOn generalizing log table own cache with
  | pure x => simp [SignatureAlg.runWithSigningOracle]
  | query_bind t k ih =>
    rcases t with t | msg
    · simp only [SignatureAlg.runWithSigningOracle, simulateQ_bind, simulateQ_spec_query,
        WriterT.run_bind', QueryImpl.add_apply_inl, QueryImpl.passthrough_add,
        QueryImpl.liftTarget_apply, QueryImpl.id'_apply, WriterT.run_monadLift', StateT.run_bind,
        chainCmaTranslate_apply, StateT.run_mk, simulateQ_map, StateT.run_map, map_bind,
        bind_map_left, Functor.map_map] at ih ⊢
      have hlift := SignatureAlg.runWithSigningOracle_liftM
        (games.fsSignatureAlg P keygen statement) pk sk
        ((games.chainTranslate t).run (table, own))
      simp only [SignatureAlg.runWithSigningOracle, QueryImpl.passthrough_add] at hlift
      rw [hlift, simulateQ_map, StateT.run_map, bind_map_left]
      refine bind_congr fun a => ?_
      convert ih a.1.1 log a.1.2.1 a.1.2.2 a.2 using 2 <;> funext z <;> simp
    · have hR := run_simulateQ_runWithSigningOracle_chainCmaTranslate P keygen statement pk sk
        msg table own cache
      simp only [SignatureAlg.runWithSigningOracle, QueryImpl.passthrough_add] at hR
      simp only [SignatureAlg.runWithSigningOracle, simulateQ_bind, simulateQ_spec_query,
        WriterT.run_bind', QueryImpl.add_apply_inr, QueryImpl.passthrough_add, StateT.run_bind,
        simulateQ_map, StateT.run_map, map_bind, Functor.map_map] at ih ⊢
      rw [hR, run_simulateQ_chainTranslate_signingOracle, bind_map_left, bind_map_left]
      refine bind_congr fun z => ?_
      convert ih z.1.1 (log ++ [⟨msg, z.1.1⟩]) (games.chainEntries (statement pk msg)
        z.1.1.messages z.1.2 rounds le_rfl ++ table) own z.2 using 2 <;> funext a <;> simp

/-- The chained scheme's signing-oracle run under the translator is a reshuffling of the prefix
scheme's signing-oracle run of the adversary under `chainCmaTranslate`. -/
theorem run_simulateQ_chainTranslate_runWithSigningOracle (P : games.FSProver SK)
    (keygen : ProbComp (PK × SK)) (statement : PK → Msg → games.Statement) (pk : PK) (sk : SK)
    {α : Type} (oa : OracleComp ((unifSpec + games.chainSpec) + (Msg →ₒ games.FSProof)) α)
    (s : games.ChainTable × games.chainSpec.QueryCache) (cache : games.fsSpec.QueryCache) :
    (simulateQ games.fsSpec.romImpl ((simulateQ games.chainTranslate
        ((games.fsChainSignatureAlg P keygen statement).runWithSigningOracle pk sk oa)).run
          s)).run cache =
      (fun z => (((z.1.1.1, z.1.2), z.1.1.2), z.2)) <$>
        (simulateQ games.fsSpec.romImpl
          ((games.fsSignatureAlg P keygen statement).runWithSigningOracle pk sk
            ((simulateQ (games.chainCmaTranslate statement pk) oa).run s))).run cache := by
  have h := congrArg (fun x => (fun w => (((w.1, w.2.1), w.2.2.1), w.2.2.2)) <$> x)
    (run_simulateQ_chainCmaTranslate P keygen statement pk sk oa [] s.1 s.2 cache)
  simpa only [Functor.map_map, List.nil_append, Prod.mk.eta, id_map'] using h

omit [DecidableEq games.ChainKey] [DecidableEq games.ChainQuery] [DecidableEq games.FSQuery] in
/-- The chosen-message experiment of the chained scheme makes at most `qH + qS * rounds + rounds`
chained queries: the adversary's own, `rounds` for each signature, and `rounds` to verify. -/
theorem isQueryBoundP_unforgeableExperiment_fsChainSignatureAlg (P : games.FSProver SK)
    (keygen : ProbComp (PK × SK)) (statement : PK → Msg → games.Statement)
    (adv : SignatureAlg.UnforgeableAdversary (games.fsChainSignatureAlg P keygen statement))
    {qS qH : ℕ}
    (hH : ∀ pk, (adv.main pk).IsQueryBoundP
      (SignatureAlg.IsHashQuery (hs := games.chainSpec) (M := Msg) (S := games.FSProof)) qH)
    (hS : ∀ pk, (adv.main pk).IsQueryBoundP
      (SignatureAlg.IsSignQuery (hs := games.chainSpec) (M := Msg) (S := games.FSProof)) qS) :
    (SignatureAlg.unforgeableExperiment adv).IsQueryBoundP (fun t => t.isRight = true)
      (qH + qS * rounds + rounds) := by
  have hpred : ∀ t : (unifSpec + games.chainSpec).Domain,
      t.isRight = true ↔ SignatureAlg.IsAmbientHashQuery (hs := games.chainSpec) t := by
    rintro (_ | _) <;> simp [SignatureAlg.IsAmbientHashQuery]
  rw [SignatureAlg.unforgeableExperiment]
  refine (isQueryBoundP_bind (n := 0) (m := qH + qS * rounds + rounds)
    (isQueryBoundP_liftM_isRight (hs := games.chainSpec) keygen) fun keys _ => ?_).mono
      (by simp)
  refine isQueryBoundP_bind (n := qH + qS * rounds) (m := rounds)
    ((isQueryBoundP_congr_pred hpred).2 (SignatureAlg.isQueryBoundP_runWithSigningOracle _ _ _ _
      (hH keys.1) (hS keys.1) fun msg => (isQueryBoundP_congr_pred hpred).1
        (isQueryBoundP_fsChainSign P _ _))) fun z _ => ?_
  refine (isQueryBoundP_bind (n := rounds) (m := 0) ?_ fun _ _ => by simp).mono (by simp)
  simp only [fsChainSignatureAlg, fsChainVerify, fsChainVerifyTrace, isQueryBoundP_map_iff]
  exact isQueryBoundP_bind (m := 0) (games.isQueryBoundP_fsChainTrace _ _ rounds le_rfl)
    fun _ _ => by simp

/-- **Chosen-message security with chained hashing reduces to prefix hashing.** Let the extended
context determine the challenge that extended it, and let every challenge value have probability
at most `β`. An adversary against the chained scheme making at most `qH` chained and `qS` signing
queries wins the chosen-message game in the random oracle model with probability at most that of
the translated adversary `chainCmaAdversary` against the prefix scheme, plus the collision term
for `qH + qS * rounds + rounds` chained queries. -/
theorem unforgeableAdvantage_fsChainSignatureAlg_le_chainCmaAdversary {β : ℝ≥0∞}
    (hpoint : ∀ (round : Fin rounds) (challenge : games.Challenge round),
      Pr{let u ← games.sampleChallenge round}[u = challenge] ≤ β)
    (hextend : ∀ round context message challenge context' message' challenge',
      games.extend round context message challenge =
        games.extend round context' message' challenge' → challenge = challenge')
    (P : games.FSProver SK) (keygen : ProbComp (PK × SK))
    (statement : PK → Msg → games.Statement)
    (adv : SignatureAlg.UnforgeableAdversary (games.fsChainSignatureAlg P keygen statement))
    {qS qH : ℕ}
    (hH : ∀ pk, (adv.main pk).IsQueryBoundP
      (SignatureAlg.IsHashQuery (hs := games.chainSpec) (M := Msg) (S := games.FSProof)) qH)
    (hS : ∀ pk, (adv.main pk).IsQueryBoundP
      (SignatureAlg.IsSignQuery (hs := games.chainSpec) (M := Msg) (S := games.FSProof)) qS) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom games.chainSpec) adv ≤
      SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom games.fsSpec)
          (games.chainCmaAdversary P keygen statement adv) +
        (((qH + qS * rounds + rounds : ℕ) : ℝ≥0∞) * β +
          ((qH + qS * rounds + rounds : ℕ) : ℝ≥0∞) * ((qH + qS * rounds + rounds : ℕ) : ℝ≥0∞) *
            (2 * β)) := by
  rw [SignatureAlg.unforgeableAdvantage, SignatureAlg.unforgeableAdvantage,
    ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist, StateT.run'_eq, StateT.run'_eq,
    ← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton, prEvent_map, prEvent_map]
  refine (games.prEvent_run_chainRomImpl_le hpoint hextend _
    (isQueryBoundP_unforgeableExperiment_fsChainSignatureAlg P keygen statement adv hH hS)
      (· = true)).trans (add_le_add ?_ le_rfl)
  refine prEvent_le_of_relTriple ?_ (R := fun l r => l.1.1 = r.1) fun l r h hl => h ▸ hl
  simp only [SignatureAlg.unforgeableExperiment, simulateQ_bind, StateT.run_bind,
    run_simulateQ_chainTranslate_runWithSigningOracle, chainCmaAdversary,
    SignatureAlg.runWithSigningOracle_map, bind_map_left]
  simp only [fsChainSignatureAlg, fsSignatureAlg, run_simulateQ_chainTranslate_liftM,
    simulateQ_map, StateT.run_map, bind_map_left, OracleSpec.simulateQ_romImpl_liftM_run]
  refine relTriple_bind (relTriple_refl _) fun keys keys' (hkeys : keys = keys') => ?_
  subst hkeys
  refine relTriple_bind (relTriple_refl _) fun z z' (hz : z = z') => ?_
  subst hz
  simp only [fsChainVerify, fsVerify, simulateQ_map, StateT.run_map, bind_map_left,
    Prod.map_fst, Prod.map_snd, id_eq]
  refine relTriple_bind (games.relTriple_fsChainVerifyTrace_translate _ _ _ _ _)
    fun l r ⟨hverdict, hcache⟩ => ?_
  simp only [simulateQ_pure, StateT.run_pure]
  exact relTriple_pure_pure (by simp [hverdict])

end cma

end RoundByRound.KnowledgeExtractionFamily
