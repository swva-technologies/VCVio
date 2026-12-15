/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Hall
-/

module

public import VCVio.CryptoFoundations.FiatShamir.RoundByRound
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBadCoupling
public import VCVio.ProgramLogic.Relational.SimulateQ.Resource

/-!
# Multi-round Fiat–Shamir with chained hashing

The transform of `VCVio.CryptoFoundations.FiatShamir.RoundByRound` derives each challenge from
the whole context before its round. Implementations hash a chain instead: the first challenge
from the statement and the first message, and each later challenge from the previous challenge
and the round's message. This file models that oracle, `chainSpec`, and reduces its extraction
experiment to the prefix-hashed one.

* `ChainKey`, `chainSpec`: the chained oracle's queries are a round, a key (the statement or a
  previous challenge) and a message.
* `fsChainTrace`, `fsChainVerifyTrace`, `fsChainExtractionRun`: the verifier walk, the verifier
  and the extraction experiment with chained hashing.
* `chainTranslate`, `chainAdversary`: an adversary against the chained oracle, run against the
  prefix oracle. It keeps a table from each challenge it has received to the context it extends,
  and answers a chained query whose key it cannot place with a sample of its own.
* `relTriple_fsChainTrace_translate`: the translated chained verifier is the prefix verifier,
  from any table.
* `prEvent_fsChainExtractionRun_le`: an event of the chained extraction experiment is at most as
  likely as in the prefix experiment of `chainAdversary`, plus a collision term in the number of
  chained queries and the challenges' point probability.
* `prEvent_fsChainExtractionRun_not_relation_le`: with round-by-round knowledge, an accepted
  chained proof without a valid candidate witness has probability at most
  `(q + rounds) * ε` plus that collision term.
-/

public section

open OracleComp OracleSpec OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace RoundByRound.KnowledgeExtractionFamily

variable {rounds : ℕ} (games : KnowledgeExtractionFamily rounds)

/-! ## The chained oracle -/

/-- A key of the chained oracle: the statement, for the first round, or a challenge of an earlier
round. -/
abbrev ChainKey : Type := games.Statement ⊕ (Σ round : Fin rounds, games.Challenge round)

/-- A query of the chained oracle: a round, a key and the prover's message of the round. -/
abbrev ChainQuery : Type := (round : Fin rounds) × games.ChainKey × games.Message round

/-- The chained oracle: a query at a round answers a challenge of that round. -/
@[expose, reducible] def chainSpec : OracleSpec games.ChainQuery :=
  fun query => games.Challenge query.1

/-- The chained oracle answers a query at a round with that round's uniform challenge sampler. -/
@[expose, instance_reducible] def chainSpec.sampleable (query : games.ChainQuery) :
    SampleableType (games.chainSpec.Range query) :=
  games.challengeSampleable query.1

attribute [local instance] chainSpec.sampleable fsSpec.sampleable


/-- The verifier walk with chained hashing through the first `stage` rounds: each challenge is
the chained oracle's answer at the round, the key so far and the round's message. It returns the
context after `stage` rounds, the key for the next round and the extractor's candidates. -/
@[expose] def fsChainTrace (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round) :
    (stage : ℕ) → (h : stage ≤ rounds) →
      OracleComp (unifSpec + games.chainSpec)
        (games.Context ⟨stage, by omega⟩ × games.ChainKey × List games.Witness)
  | 0, _ => pure (games.initialContext input, .inl input, [])
  | stage + 1, h => do
      let trace ← fsChainTrace input messages stage (by omega)
      let round : Fin rounds := ⟨stage, by omega⟩
      let challenge ← query (spec := unifSpec + games.chainSpec)
        (Sum.inr ⟨round, trace.2.1, messages round⟩)
      return (games.extend round trace.1 (messages round) challenge, .inr ⟨round, challenge⟩,
        games.extract round trace.1 (messages round) :: trace.2.2)

section verifier

variable [DecidableEq games.ChainQuery]
  [∀ context message, Decidable (games.rejects context message)]

/-- The Fiat–Shamir verifier with chained hashing, with the extractor's candidates. -/
@[expose] def fsChainVerifyTrace (input : games.Statement) (proof : games.FSProof) :
    OracleComp (unifSpec + games.chainSpec) (Bool × List games.Witness) := do
  let trace ← games.fsChainTrace input proof.messages rounds le_rfl
  return (!decide (games.rejects trace.1 proof.final), trace.2.2)

/-- The extraction experiment with chained hashing: the adversary and then the verifier against
the lazily sampled chained oracle, from the empty cache. -/
@[expose] def fsChainExtractionRun
    (adversary : OracleComp (unifSpec + games.chainSpec) (games.Statement × games.FSProof)) :
    ProbComp ((games.Statement × Bool × List games.Witness) × games.chainSpec.QueryCache) :=
  (simulateQ games.chainSpec.romImpl (do
    let (input, proof) ← adversary
    let verdict ← games.fsChainVerifyTrace input proof
    return (input, verdict))).run ∅

end verifier

/-- The chained verifier walk through `stage` rounds makes `stage` chained queries. -/
theorem isQueryBoundP_fsChainTrace (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round) :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      IsQueryBoundP (games.fsChainTrace input messages stage h) (fun t => t.isRight = true) stage
  | 0, _ => by simp [fsChainTrace]
  | stage + 1, h => by
    simp only [fsChainTrace]
    refine isQueryBoundP_bind (isQueryBoundP_fsChainTrace input messages stage (by omega))
      fun _ _ => ?_
    exact isQueryBoundP_bind (n := 1) (m := 0)
      ((isQueryBoundP_query_iff _ (Sum.inr _) 1).2 fun _ => Nat.one_pos) fun _ _ => by simp

/-! ## Collisions and the flagged chained oracle -/

/-- A fresh challenge at a chained query **collides** with a cache when it is the key of that
query or of a cached query, or a cached challenge of the same round. -/
@[expose] def ChainCollision (cache : games.chainSpec.QueryCache) (query : games.ChainQuery)
    (challenge : games.Challenge query.1) : Prop :=
  query.2.1 = .inr ⟨query.1, challenge⟩ ∨ ∃ entry ∈ cache.toSet,
    entry.1.2.1 = .inr ⟨query.1, challenge⟩ ∨
      (⟨entry.1.1, entry.2⟩ : Σ round, games.Challenge round) = ⟨query.1, challenge⟩

/-- Under no collision, a cached query's key is not the new challenge. -/
theorem key_ne_of_not_chainCollision {cache : games.chainSpec.QueryCache}
    {query query' : games.ChainQuery} {challenge : games.Challenge query.1}
    (hcol : ¬ games.ChainCollision cache query challenge) (hsome : (cache query').isSome) :
    query'.2.1 ≠ .inr ⟨query.1, challenge⟩ := by
  intro h
  obtain ⟨value, hv⟩ := Option.isSome_iff_exists.1 hsome
  exact hcol (Or.inr ⟨⟨query', value⟩, hv, Or.inl h⟩)

/-- An event that at most one challenge satisfies has probability at most `β`. -/
theorem prEvent_challenge_le_of_unique {β : ℝ≥0∞}
    (hpoint : ∀ (round : Fin rounds) (challenge : games.Challenge round),
      Pr{let u ← games.sampleChallenge round}[u = challenge] ≤ β)
    (round : Fin rounds) (p : games.Challenge round → Prop)
    (hp : ∀ u u', p u → p u' → u = u') :
    Pr{let u ← games.sampleChallenge round}[p u] ≤ β := by
  by_cases h : ∃ u, p u
  · obtain ⟨u₀, hu₀⟩ := h
    exact (prEvent_mono_of_support _ _ _ fun u _ hu => hp u u₀ hu hu₀).trans (hpoint round u₀)
  · push Not at h
    rw [prEvent_eq_zero_of_forall_mem_support _ _ fun u _ => h u]
    exact zero_le

/-- **A fresh challenge collides** with a cache with probability at most
`(1 + 2 * cache.enncard) * β`: it must be the query's key, or one cached query's key or answer,
and each of these is one challenge. -/
theorem prEvent_chainCollision_le {β : ℝ≥0∞}
    (hpoint : ∀ (round : Fin rounds) (challenge : games.Challenge round),
      Pr{let u ← games.sampleChallenge round}[u = challenge] ≤ β)
    (cache : games.chainSpec.QueryCache)
    (query : games.ChainQuery) :
    Pr{let u ← games.sampleChallenge query.1}[games.ChainCollision cache query u] ≤
      (1 + 2 * cache.enncard) * β := by
  have hkey : ∀ (key : games.ChainKey) u u', key = .inr ⟨query.1, u⟩ →
      key = .inr ⟨query.1, u'⟩ → u = u' := by
    rintro key u u' rfl h
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
  refine (prEvent_or_le _ _ _).trans ?_
  have hsum : (1 + 2 * cache.enncard) * β = β + 2 * β * (cache.toSet.encard : ℝ≥0∞) := by
    rw [QueryCache.enncard]
    ring
  rw [hsum]
  refine add_le_add (games.prEvent_challenge_le_of_unique hpoint _ _ (hkey _)) ?_
  refine prEvent_exists_mem_le_encard_mul _ _ _ fun entry _ => (prEvent_or_le _ _ _).trans ?_
  rw [two_mul]
  refine add_le_add (games.prEvent_challenge_le_of_unique hpoint _ _ (hkey _)) ?_
  refine games.prEvent_challenge_le_of_unique hpoint _ _ fun u u' h h' => ?_
  exact eq_of_heq (Sigma.mk.inj (h.symm.trans h')).2

section flag

variable [DecidableEq games.ChainQuery]

/-- The chained random oracle with a flag that records a collision: a fresh challenge sets the
flag when it collides with the cache before it (`ChainCollision`). -/
@[expose] noncomputable def chainFlagImpl :
    QueryImpl (unifSpec + games.chainSpec) (StateT (games.chainSpec.QueryCache × Bool) ProbComp) :=
  ⟨fun t => match t with
    | .inl n => StateT.mk fun s => (·, s) <$> query (spec := unifSpec) n
    | .inr q => StateT.mk fun s => match s.1 q with
      | some challenge => pure (challenge, s)
      | none => (fun challenge => (challenge, (s.1.cacheQuery q challenge,
          s.2 || @decide (games.ChainCollision s.1 q challenge) (Classical.propDecidable _))))
            <$> ($ᵗ games.Challenge q.1)⟩

/-- The flagged chained oracle, with the flag forgotten, is the chained random oracle. -/
theorem map_run_chainFlagImpl (t : (unifSpec + games.chainSpec).Domain)
    (s : games.chainSpec.QueryCache × Bool) :
    Prod.map id Prod.fst <$> (games.chainFlagImpl t).run s =
      (games.chainSpec.romImpl t).run s.1 := by
  obtain ⟨cache, flag⟩ := s
  rcases t with n | q
  · simp only [chainFlagImpl, StateT.run_mk, Functor.map_map, OracleSpec.romImpl,
      QueryImpl.add_apply_inl, unifFwdImpl, QueryImpl.liftTarget_apply, StateT.run_liftM,
      bind_pure_comp]
    rfl
  · simp only [chainFlagImpl, StateT.run_mk, OracleSpec.romImpl, QueryImpl.add_apply_inr,
      randomOracle.run_eq]
    rcases cache q with _ | challenge
    · simp only [Functor.map_map, bind_pure_comp]
      rfl
    · simp

/-- The flagged chained oracle never clears its flag. -/
theorem chainFlagImpl_flag_mono (t : (unifSpec + games.chainSpec).Domain)
    (s : games.chainSpec.QueryCache × Bool) (hs : s.2 = true)
    (z) (hz : z ∈ support ((games.chainFlagImpl t).run s)) : z.2.2 = true := by
  obtain ⟨cache, flag⟩ := s
  subst hs
  rcases t with n | q
  · simp only [chainFlagImpl, StateT.run_mk, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    rfl
  · simp only [chainFlagImpl, StateT.run_mk] at hz
    rcases h : cache q with _ | challenge <;> simp only [h, support_map, support_pure] at hz
    · obtain ⟨_, -, rfl⟩ := hz
      simp
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      rfl

/-- The probability that a flag is set after a step and a continuation is at most the
probability that the step sets it, plus the expected probability that the continuation sets it
from the steps that leave it unset. -/
theorem prEvent_bind_flag_le {γ δ σ : Type} (mx : ProbComp (γ × σ × Bool))
    (k : γ × σ × Bool → ProbComp (δ × σ × Bool)) :
    Pr{let z ← mx >>= k}[z.2.2 = true] ≤ Pr{let z ← mx}[z.2.2 = true] +
      wp mx fun z => if z.2.2 then 0 else Pr{let w ← k z}[w.2.2 = true] := by
  rw [prEvent_eq_wp_indicator, wp_bind, prEvent_eq_wp_indicator, ← wp_add]
  refine wp_mono _ fun z => ?_
  rw [← prEvent_eq_wp_indicator]
  by_cases h : z.2.2 = true
  · simp only [h, ↓reduceIte, add_zero]
    exact prEvent_le_one _
  · simp [h]

/-- **The probability of a collision in a run.** A computation that makes at most `q` chained
queries sets the flag of `chainFlagImpl`, from the empty cache, with probability at most
`q * β + q * q * (2 * β)`. -/
theorem prEvent_chainFlagImpl_flag_le {β : ℝ≥0∞}
    (hpoint : ∀ (round : Fin rounds) (challenge : games.Challenge round),
      Pr{let u ← games.sampleChallenge round}[u = challenge] ≤ β)
    {α : Type} (oa : OracleComp (unifSpec + games.chainSpec) α)
    {q : ℕ} (hq : oa.IsQueryBoundP (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ games.chainFlagImpl oa).run (∅, false)}[z.2.2 = true] ≤
      q * β + q * q * (2 * β) := by
  have hstep : ∀ (t : (unifSpec + games.chainSpec).Domain) (cache : games.chainSpec.QueryCache),
      Pr{let z ← (games.chainFlagImpl t).run (cache, false)}[z.2.2 = true] ≤
        (if t.isRight = true then (1 + 2 * cache.enncard) * β else 0) := by
    rintro (n | query) cache
    · simp only [chainFlagImpl, StateT.run_mk, prEvent_map,
        Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
      simp
    · simp only [chainFlagImpl, StateT.run_mk, Sum.isRight_inr, ↓reduceIte]
      rcases cache query with _ | challenge
      · simp only [prEvent_map, Bool.false_or, decide_eq_true_eq]
        exact games.prEvent_chainCollision_le hpoint cache query
      · simp
  have hbad := prEvent_bad_simulateQ_run_le_expectedQuerySlack games.chainFlagImpl
    (fun t => t.isRight = true) (fun cache => 1 + 2 * cache.enncard) β
    (fun t cache ht k => (prEvent_bind_flag_le _ k).trans
      (add_le_add ((hstep t cache).trans_eq (by simp [ht])) le_rfl))
    (fun t cache ht k => (prEvent_bind_flag_le _ k).trans (by
      rw [nonpos_iff_eq_zero.1 ((hstep t cache).trans_eq (by simp [ht])), zero_add]))
    oa hq ∅
  have hfun : (fun cache : games.chainSpec.QueryCache => (1 + 2 * cache.enncard) * β) =
      fun cache => β + cache.enncard * (2 * β) := by
    funext cache
    ring
  rw [hfun] at hbad
  refine hbad.trans ((expectedQuerySlack_resource_le games.chainFlagImpl
    (fun t => t.isRight = true) (fun _ => False) QueryCache.enncard β (2 * β) ?_ ?_ oa hq
    (isQueryBoundP_false oa 0) ∅).trans ?_)
  · rintro (n | query) ⟨cache, flag⟩ - - z hz
    · simp only [chainFlagImpl, StateT.run_mk, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact le_self_add
    · simp only [chainFlagImpl, StateT.run_mk] at hz
      rcases h : cache query with _ | challenge <;> simp only [h, support_map, support_pure] at hz
      · obtain ⟨_, -, rfl⟩ := hz
        exact QueryCache.enncard_cacheQuery_le _ _ _
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        exact le_self_add
  · rintro (n | query) ⟨cache, flag⟩ - hc - z hz
    · simp only [chainFlagImpl, StateT.run_mk, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact le_rfl
    · simp at hc
  · simp

end flag

/-! ## Translation to the prefix oracle -/

/-- The translator's table: each key it has produced, with the stage and context it extends to. -/
abbrev ChainTable : Type :=
  List (games.ChainKey × (Σ stage : Fin (rounds + 1), games.Context stage))

variable [DecidableEq games.ChainKey]

/-- The stage and context a key stands for: the initial context of a statement, or the newest
table entry of a challenge. -/
@[expose] def chainContext (table : games.ChainTable) :
    games.ChainKey → Option (Σ stage : Fin (rounds + 1), games.Context stage)
  | .inl input => some ⟨0, games.initialContext input⟩
  | .inr key => table.lookup (.inr key)

/-- The context before the round of a chained query, when its key stands for a context of that
stage. -/
@[expose] def chainPoint (table : games.ChainTable) (query : games.ChainQuery) :
    Option (games.Context query.1.castSucc) :=
  (games.chainContext table query.2.1).bind fun context =>
    if h : context.1 = query.1.castSucc then some (h ▸ context.2) else none

section translate

variable [DecidableEq games.ChainQuery]

/-- The translator from the chained oracle to the prefix oracle. A chained query whose key stands
for the context before its round is forwarded to the prefix oracle at that context, and the
answer, as a key, is entered in the table with the context it extends to. Any other chained query
is answered from a cache of the translator's own, by a fresh sample when it is new. -/
@[expose, simps] def chainTranslate :
    QueryImpl (unifSpec + games.chainSpec)
      (StateT (games.ChainTable × games.chainSpec.QueryCache)
        (OracleComp (unifSpec + games.fsSpec))) :=
  ⟨fun t => match t with
    | .inl n => StateT.mk fun s => (·, s) <$> query (spec := unifSpec + games.fsSpec) (.inl n)
    | .inr q => StateT.mk fun s => match games.chainPoint s.1 q with
        | some context =>
            (fun challenge => (challenge, ((.inr ⟨q.1, challenge⟩,
              ⟨q.1.succ, games.extend q.1 context q.2.2 challenge⟩) :: s.1, s.2))) <$>
              query (spec := unifSpec + games.fsSpec) (.inr ⟨q.1, context, q.2.2⟩)
        | none => match s.2 q with
          | some challenge => pure (challenge, s)
          | none => (fun challenge => (challenge, (s.1, s.2.cacheQuery q challenge))) <$>
              liftM ($ᵗ games.Challenge q.1)⟩

/-- **The translated adversary**: a chained-oracle adversary run against the prefix oracle
through `chainTranslate`, from the empty table and cache. -/
@[expose] def chainAdversary {α : Type} (adversary : OracleComp (unifSpec + games.chainSpec) α) :
    OracleComp (unifSpec + games.fsSpec) α :=
  Prod.fst <$> (simulateQ games.chainTranslate adversary).run ([], ∅)

/-- The translated adversary makes at most as many prefix queries as the adversary makes chained
queries. -/
theorem isQueryBoundP_chainAdversary {α : Type}
    (adversary : OracleComp (unifSpec + games.chainSpec) α) {q : ℕ}
    (hq : adversary.IsQueryBoundP (fun t => t.isRight = true) q) :
    (games.chainAdversary adversary).IsQueryBoundP (fun t => t.isRight = true) q := by
  rw [chainAdversary, isQueryBoundP_map_iff]
  refine hq.simulateQ_run_StateT_of_step (fun t s => ?_) _
  rcases t with n | query
  · simp only [chainTranslate_apply, StateT.run_mk, Sum.isRight_inl, Bool.false_eq_true,
      ↓reduceIte, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ (Sum.inl n) 0).2 fun h => by simp at h
  · simp only [chainTranslate_apply, StateT.run_mk, Sum.isRight_inr, ↓reduceIte]
    rcases games.chainPoint s.1 query with _ | context
    · rcases s.2 query with _ | challenge
      · simp only [isQueryBoundP_map_iff]
        exact (isQueryBoundP_liftM_isRight (hs := games.fsSpec) _).mono (Nat.zero_le _)
      · simp
    · simp only [isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ (Sum.inr _) 1).2 fun _ => Nat.one_pos

variable [DecidableEq games.FSQuery]

/-- **The translated chained verifier walk is the prefix verifier walk**, from any table and
cache of the translator and any cache of the prefix oracle: the two runs are coupled with equal
contexts, candidates and prefix caches, and the returned key stands, in the final table, for the
returned context. Each walked key is either the statement or the newest table entry, which the
walk itself has just made. -/
theorem relTriple_fsChainTrace_translate (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round) :
    ∀ (stage : ℕ) (h : stage ≤ rounds) (table : games.ChainTable)
      (cache : games.chainSpec.QueryCache) (prefixCache : games.fsSpec.QueryCache),
      RelTriple ((simulateQ games.fsSpec.romImpl ((simulateQ games.chainTranslate
          (games.fsChainTrace input messages stage h)).run (table, cache))).run prefixCache)
        ((simulateQ games.fsSpec.romImpl (games.fsTrace input messages stage h)).run prefixCache)
        (fun l r => l.1.1.1 = r.1.1 ∧ l.1.1.2.2 = r.1.2 ∧ l.2 = r.2 ∧
          games.chainContext l.1.2.1 l.1.1.2.1 = some ⟨⟨stage, by omega⟩, l.1.1.1⟩)
  | 0, _, table, cache, prefixCache => by
    simp only [fsChainTrace, fsTrace, simulateQ_pure, StateT.run_pure]
    exact relTriple_pure_pure ⟨rfl, rfl, rfl, rfl⟩
  | stage + 1, h, table, cache, prefixCache => by
    simp only [fsChainTrace, fsTrace, simulateQ_bind, StateT.run_bind]
    refine relTriple_bind (relTriple_fsChainTrace_translate input messages stage (by omega)
      table cache prefixCache) fun l r hlr => ?_
    obtain ⟨⟨⟨context, key, witnesses⟩, table', cache'⟩, prefixCache'⟩ := l
    obtain ⟨⟨context', witnesses'⟩, prefixCache''⟩ := r
    obtain ⟨rfl, rfl, rfl, hkey⟩ := hlr
    have hpoint : games.chainPoint table' ⟨⟨stage, by omega⟩, key, messages ⟨stage, by omega⟩⟩ =
        some context := by
      simp [chainPoint, hkey]
    simp only [simulateQ_HasQuery_query, chainTranslate_apply, hpoint, StateT.run_mk, simulateQ_map,
      StateT.run_map, bind_map_left, simulateQ_pure, StateT.run_pure]
    refine relTriple_bind (relTriple_refl _) fun z z' (hz : z = z') => ?_
    subst hz
    exact relTriple_pure_pure ⟨rfl, rfl, rfl, by simp [chainContext]⟩

end translate

/-- A chained query is placed at a context exactly when its key stands for that context at the
stage before the query's round. -/
theorem chainPoint_eq_some_iff (table : games.ChainTable) (query : games.ChainQuery)
    (context : games.Context query.1.castSucc) :
    games.chainPoint table query = some context ↔
      games.chainContext table query.2.1 = some ⟨query.1.castSucc, context⟩ := by
  rcases h : games.chainContext table query.2.1 with _ | ⟨stage, context'⟩
  · simp [chainPoint, h]
  · simp only [chainPoint, h, Option.bind_some, Option.some.injEq, Sigma.mk.injEq]
    constructor
    · intro h'
      split_ifs at h' with hs
      · subst hs
        simp only [Option.some.injEq] at h'
        exact ⟨rfl, heq_of_eq h'⟩
    · rintro ⟨rfl, h'⟩
      simp [eq_of_heq h']

/-- The cache the translator and the prefix oracle together present as the chained oracle: a
chained query placed at a context reads the prefix oracle's cache there, any other query the
translator's own cache. -/
@[expose] def chainResolved (table : games.ChainTable) (own : games.chainSpec.QueryCache)
    (prefixCache : games.fsSpec.QueryCache) : games.chainSpec.QueryCache :=
  .ofFn fun query => match games.chainPoint table query with
    | some context => prefixCache ⟨query.1, context, query.2.2⟩
    | none => own query

/-- The invariant of the translator's state against the prefix oracle's cache: the table places
each cached challenge at the context it extends to, every table entry comes from a cached
challenge, the translator's own cache holds only queries it cannot place, and every cached prefix
query is at a context some key stands for. -/
structure ChainInvariant (table : games.ChainTable) (own : games.chainSpec.QueryCache)
    (prefixCache : games.fsSpec.QueryCache) : Prop where
  lookup_of_cached : ∀ (round : Fin rounds) (context : games.Context round.castSucc)
    (message : games.Message round) (challenge : games.Challenge round),
    prefixCache ⟨round, context, message⟩ = some challenge →
      table.lookup (.inr ⟨round, challenge⟩) =
        some ⟨round.succ, games.extend round context message challenge⟩
  cached_of_lookup : ∀ key value, table.lookup key = some value →
    ∃ (round : Fin rounds) (context : games.Context round.castSucc)
      (message : games.Message round) (challenge : games.Challenge round),
      key = .inr ⟨round, challenge⟩ ∧
        value = ⟨round.succ, games.extend round context message challenge⟩ ∧
        prefixCache ⟨round, context, message⟩ = some challenge
  own_unplaced : ∀ query, (own query).isSome → games.chainPoint table query = none
  cached_placed : ∀ (round : Fin rounds) (context : games.Context round.castSucc)
    (message : games.Message round), (prefixCache ⟨round, context, message⟩).isSome →
      ∃ key, games.chainContext table key = some ⟨round.castSucc, context⟩

variable {games} in
/-- Under the invariant, a stage and context stand for at most one key, when an extended context
determines the challenge that extended it. -/
theorem ChainInvariant.chainContext_injective {table : games.ChainTable}
    {own : games.chainSpec.QueryCache} {prefixCache : games.fsSpec.QueryCache}
    (hinv : games.ChainInvariant table own prefixCache)
    (hextend : ∀ round context message challenge context' message' challenge',
      games.extend round context message challenge =
        games.extend round context' message' challenge' → challenge = challenge')
    {key key' : games.ChainKey} {value : Σ stage : Fin (rounds + 1), games.Context stage}
    (h : games.chainContext table key = some value)
    (h' : games.chainContext table key' = some value) : key = key' := by
  rcases key with input | key <;> rcases key' with input' | key'
  · simp only [chainContext, Option.some.injEq] at h h'
    subst h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
    have := congrArg (games.statement 0) h'
    rw [games.statement_initial, games.statement_initial] at this
    rw [this]
  · have h0 := congrArg (Option.map Sigma.fst) h
    obtain ⟨round, _, _, _, _, hv, _⟩ := hinv.cached_of_lookup _ _ h'
    simp only [chainContext, hv, Option.map_some, Option.some.injEq] at h0
    exact absurd h0.symm (Fin.succ_ne_zero round)
  · have h0 := congrArg (Option.map Sigma.fst) h'
    obtain ⟨round, _, _, _, _, hv, _⟩ := hinv.cached_of_lookup _ _ h
    simp only [chainContext, hv, Option.map_some, Option.some.injEq] at h0
    exact absurd h0.symm (Fin.succ_ne_zero round)
  · simp only [chainContext] at h h'
    obtain ⟨round, context, message, challenge, hk, rfl, -⟩ := hinv.cached_of_lookup _ _ h
    obtain ⟨round', context', message', challenge', hk', hv, -⟩ := hinv.cached_of_lookup _ _ h'
    obtain ⟨hr, hc⟩ := Sigma.mk.inj hv
    obtain rfl := Fin.succ_injective _ hr
    obtain rfl := hextend _ _ _ _ _ _ _ (eq_of_heq hc)
    rw [Sum.inr.injEq] at hk hk'
    rw [hk, hk']

/-! ### The table after a new entry -/

theorem lookup_cons_of_ne {table : games.ChainTable} {key key' : games.ChainKey}
    {value : Σ stage : Fin (rounds + 1), games.Context stage} (h : key ≠ key') :
    ((key', value) :: table).lookup key = table.lookup key := by
  rw [List.lookup_cons, beq_false_of_ne h]

theorem chainContext_cons_of_ne {table : games.ChainTable} {key key' : games.ChainKey}
    {value : Σ stage : Fin (rounds + 1), games.Context stage} (h : key ≠ key') :
    games.chainContext ((key', value) :: table) key = games.chainContext table key := by
  rcases key with input | key
  · rfl
  · exact games.lookup_cons_of_ne h

theorem chainPoint_cons_of_ne {table : games.ChainTable} {query : games.ChainQuery}
    {key' : games.ChainKey} {value : Σ stage : Fin (rounds + 1), games.Context stage}
    (h : query.2.1 ≠ key') :
    games.chainPoint ((key', value) :: table) query = games.chainPoint table query := by
  simp only [chainPoint, games.chainContext_cons_of_ne h]

theorem chainResolved_of_chainPoint_some {table : games.ChainTable}
    {own : games.chainSpec.QueryCache} {prefixCache : games.fsSpec.QueryCache}
    {query : games.ChainQuery} {context : games.Context query.1.castSucc}
    (h : games.chainPoint table query = some context) :
    games.chainResolved table own prefixCache query =
      prefixCache ⟨query.1, context, query.2.2⟩ := by
  simp only [chainResolved, QueryCache.ofFn_apply, h]

theorem chainResolved_of_chainPoint_none {table : games.ChainTable}
    {own : games.chainSpec.QueryCache} {prefixCache : games.fsSpec.QueryCache}
    {query : games.ChainQuery} (h : games.chainPoint table query = none) :
    games.chainResolved table own prefixCache query = own query := by
  simp only [chainResolved, QueryCache.ofFn_apply, h]

variable {games} in
/-- Under the invariant, a challenge that does not collide with the presented cache is not yet a
key of the table. -/
theorem ChainInvariant.lookup_eq_none {table : games.ChainTable}
    {own : games.chainSpec.QueryCache} {prefixCache : games.fsSpec.QueryCache}
    (hinv : games.ChainInvariant table own prefixCache) {query : games.ChainQuery}
    {challenge : games.Challenge query.1}
    (hcol : ¬ games.ChainCollision (games.chainResolved table own prefixCache) query challenge) :
    table.lookup (.inr ⟨query.1, challenge⟩) = none := by
  rcases h : table.lookup (.inr ⟨query.1, challenge⟩) with _ | value
  · exact h
  obtain ⟨round, context, message, challenge', hkey, -, hcached⟩ :=
    hinv.cached_of_lookup _ _ h
  obtain ⟨key, hkey'⟩ := hinv.cached_placed round context message (by simp [hcached])
  have hpoint := (games.chainPoint_eq_some_iff table ⟨round, key, message⟩ context).2 hkey'
  refine absurd (Or.inr ⟨⟨⟨round, key, message⟩, challenge'⟩, ?_, Or.inr ?_⟩) hcol
  · simp [games.chainResolved_of_chainPoint_some hpoint, hcached]
  · exact (Sum.inr.inj hkey).symm

/-! ### A forwarded query -/

section forward

variable {table : games.ChainTable} {own : games.chainSpec.QueryCache}
  {prefixCache : games.fsSpec.QueryCache}
  (hextend : ∀ round context message challenge context' message' challenge',
    games.extend round context message challenge =
      games.extend round context' message' challenge' → challenge = challenge')
  {round : Fin rounds} {key : games.ChainKey} {message : games.Message round}
  {context : games.Context round.castSucc} {challenge : games.Challenge round}

variable {games} in
include hextend in
/-- Under the invariant, no key stands for the context a non-colliding challenge extends to. -/
theorem ChainInvariant.chainContext_ne_extend (hinv : games.ChainInvariant table own prefixCache)
    (hfresh : table.lookup (.inr ⟨round, challenge⟩) = none) (key' : games.ChainKey) :
    games.chainContext table key' ≠
      some ⟨round.succ, games.extend round context message challenge⟩ := by
  intro h
  rcases key' with input | key'
  · have := congrArg (Option.map Sigma.fst) h
    simp only [chainContext, Option.map_some, Option.some.injEq] at this
    exact Fin.succ_ne_zero round this.symm
  · obtain ⟨round', context', message', challenge', hk, hv, -⟩ := hinv.cached_of_lookup _ _ h
    obtain ⟨hr, hc⟩ := Sigma.mk.inj hv
    obtain rfl := Fin.succ_injective _ hr
    obtain rfl := hextend _ _ _ _ _ _ _ (eq_of_heq hc)
    simp only [chainContext] at h
    rw [hk] at h
    rw [h] at hfresh
    exact Option.some_ne_none _ hfresh

variable [DecidableEq games.FSQuery]

variable {games} in
/-- **The invariant after a forwarded query.** A chained query placed at `context`, whose prefix
point is not cached, answered by a challenge that does not collide: the table with the new entry
and the prefix cache with the new answer keep the invariant. -/
theorem ChainInvariant.forward (hinv : games.ChainInvariant table own prefixCache)
    (hpoint : games.chainPoint table ⟨round, key, message⟩ = some context)
    (hfresh : prefixCache ⟨round, context, message⟩ = none)
    (hcol : ¬ games.ChainCollision (games.chainResolved table own prefixCache)
      ⟨round, key, message⟩ challenge) :
    games.ChainInvariant ((.inr ⟨round, challenge⟩,
        ⟨round.succ, games.extend round context message challenge⟩) :: table) own
      (prefixCache.cacheQuery ⟨round, context, message⟩ challenge) := by
  have hkey : table.lookup (.inr ⟨round, challenge⟩) = none := hinv.lookup_eq_none hcol
  have hself : key ≠ .inr ⟨round, challenge⟩ := fun h => hcol (Or.inl h)
  have hctx := (games.chainPoint_eq_some_iff table ⟨round, key, message⟩ context).1 hpoint
  constructor
  · intro round' context' message' challenge' h
    by_cases hp : (⟨round', context', message'⟩ : games.FSQuery) = ⟨round, context, message⟩
    · obtain ⟨rfl, hp⟩ := Sigma.mk.inj hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hp)
      rw [QueryCache.cacheQuery_self, Option.some.injEq] at h
      subst h
      rw [List.lookup_cons, beq_self_eq_true]
    · rw [QueryCache.cacheQuery_of_ne _ _ hp] at h
      have hl := hinv.lookup_of_cached _ _ _ _ h
      have hne : (.inr ⟨round', challenge'⟩ : games.ChainKey) ≠ .inr ⟨round, challenge⟩ := by
        intro he
        rw [he, hkey] at hl
        exact Option.some_ne_none _ hl.symm
      rw [games.lookup_cons_of_ne hne, hl]
  · intro key' value h
    by_cases hk : key' = .inr ⟨round, challenge⟩
    · subst hk
      rw [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      exact ⟨round, context, message, challenge, rfl, h.symm, QueryCache.cacheQuery_self _ _ _⟩
    · rw [games.lookup_cons_of_ne hk] at h
      obtain ⟨round', context', message', challenge', hk', hv, hc⟩ := hinv.cached_of_lookup _ _ h
      refine ⟨round', context', message', challenge', hk', hv, ?_⟩
      have hne : (⟨round', context', message'⟩ : games.FSQuery) ≠ ⟨round, context, message⟩ := by
        intro he
        have hs : (prefixCache ⟨round', context', message'⟩).isSome := by simp [hc]
        rw [he, hfresh] at hs
        exact Bool.false_ne_true hs
      exact (QueryCache.cacheQuery_of_ne _ _ hne).trans hc
  · intro query' h
    have hnone := hinv.own_unplaced query' h
    have hsome : (games.chainResolved table own prefixCache query').isSome := by
      rw [games.chainResolved_of_chainPoint_none hnone]
      exact h
    rw [games.chainPoint_cons_of_ne (games.key_ne_of_not_chainCollision hcol hsome)]
    exact hnone
  · intro round' context' message' h
    by_cases hp : (⟨round', context', message'⟩ : games.FSQuery) = ⟨round, context, message⟩
    · obtain ⟨rfl, hp⟩ := Sigma.mk.inj hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hp)
      exact ⟨key, by rw [games.chainContext_cons_of_ne hself]; exact hctx⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ hp] at h
      obtain ⟨key', hk'⟩ := hinv.cached_placed _ _ _ h
      refine ⟨key', ?_⟩
      have hne : key' ≠ .inr ⟨round, challenge⟩ := by
        intro he
        rw [he] at hk'
        simp only [chainContext, hkey] at hk'
        exact Option.some_ne_none _ hk'.symm
      rw [games.chainContext_cons_of_ne hne]
      exact hk'

variable [DecidableEq games.ChainQuery]

variable {games} in
include hextend in
/-- **The presented cache after a forwarded query** is the presented cache with the new answer,
under the invariant and when the answer does not collide. -/
theorem ChainInvariant.chainResolved_forward (hinv : games.ChainInvariant table own prefixCache)
    (hpoint : games.chainPoint table ⟨round, key, message⟩ = some context)
    (hcol : ¬ games.ChainCollision (games.chainResolved table own prefixCache)
      ⟨round, key, message⟩ challenge) :
    games.chainResolved ((.inr ⟨round, challenge⟩,
        ⟨round.succ, games.extend round context message challenge⟩) :: table) own
      (prefixCache.cacheQuery ⟨round, context, message⟩ challenge) =
    (games.chainResolved table own prefixCache).cacheQuery ⟨round, key, message⟩ challenge := by
  have hkey : table.lookup (.inr ⟨round, challenge⟩) = none := hinv.lookup_eq_none hcol
  have hself : key ≠ .inr ⟨round, challenge⟩ := fun h => hcol (Or.inl h)
  have hctx := (games.chainPoint_eq_some_iff table ⟨round, key, message⟩ context).1 hpoint
  ext1 query'
  by_cases hq : query' = ⟨round, key, message⟩
  · subst hq
    rw [QueryCache.cacheQuery_self, games.chainResolved_of_chainPoint_some
      ((games.chainPoint_cons_of_ne hself).trans hpoint), QueryCache.cacheQuery_self]
  rw [QueryCache.cacheQuery_of_ne _ _ hq]
  obtain ⟨round', key', message'⟩ := query'
  by_cases hk : key' = .inr ⟨round, challenge⟩
  · subst hk
    -- The old presented cache misses the query: its key is the new challenge.
    have hold : games.chainResolved table own prefixCache
        ⟨round', .inr ⟨round, challenge⟩, message'⟩ = none := by
      rcases h : games.chainResolved table own prefixCache
          ⟨round', .inr ⟨round, challenge⟩, message'⟩ with _ | value
      · rfl
      · exact absurd rfl (games.key_ne_of_not_chainCollision hcol (by rw [h]; rfl))
    rw [hold]
    have hown : own ⟨round', .inr ⟨round, challenge⟩, message'⟩ = none := by
      have hp : games.chainPoint table ⟨round', .inr ⟨round, challenge⟩, message'⟩ = none := by
        simp only [chainPoint, chainContext, hkey, Option.bind_none]
      rw [← hold, games.chainResolved_of_chainPoint_none hp]
    rcases hp : games.chainPoint ((.inr ⟨round, challenge⟩,
        ⟨round.succ, games.extend round context message challenge⟩) :: table)
          ⟨round', .inr ⟨round, challenge⟩, message'⟩ with _ | context'
    · rw [games.chainResolved_of_chainPoint_none hp, hown]
    · rw [games.chainResolved_of_chainPoint_some hp]
      have hc' := (games.chainPoint_eq_some_iff _ _ _).1 hp
      simp only [chainContext, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hc'
      obtain ⟨hr, hc''⟩ := Sigma.mk.inj hc'
      have hround : round' ≠ round := fun h => by
        subst h
        exact absurd (congrArg Fin.val hr) (by simp)
      have hne : (⟨round', context', message'⟩ : games.FSQuery) ≠ ⟨round, context, message⟩ :=
        fun h => hround (congrArg Sigma.fst h)
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      rcases hpc : prefixCache ⟨round', context', message'⟩ with _ | c
      · rfl
      · obtain ⟨key'', hkey''⟩ := hinv.cached_placed round' context' message' (by simp [hpc])
        refine absurd ?_ (hinv.chainContext_ne_extend hextend (context := context)
          (message := message) hkey key'')
        rw [hkey'']
        exact congrArg some (Sigma.ext hr.symm hc''.symm)
  · rcases hp : games.chainPoint table ⟨round', key', message'⟩ with _ | context'
    · rw [games.chainResolved_of_chainPoint_none hp,
        games.chainResolved_of_chainPoint_none ((games.chainPoint_cons_of_ne hk).trans hp)]
    · rw [games.chainResolved_of_chainPoint_some hp,
        games.chainResolved_of_chainPoint_some ((games.chainPoint_cons_of_ne hk).trans hp)]
      refine QueryCache.cacheQuery_of_ne _ _ fun h => hq ?_
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h)
      have hc' := (games.chainPoint_eq_some_iff _ _ _).1 hp
      obtain rfl : key' = key := hinv.chainContext_injective hextend hc' hctx
      rfl

end forward

/-! ### A query answered again, and a query the translator answers itself -/

section repeated

variable {table : games.ChainTable} {own : games.chainSpec.QueryCache}
  {prefixCache : games.fsSpec.QueryCache}

/-- Two tables with the same lookups stand for the same contexts. -/
theorem chainContext_congr {table' : games.ChainTable}
    (h : ∀ key, table'.lookup key = table.lookup key) :
    games.chainContext table' = games.chainContext table := by
  funext key
  rcases key with input | key
  · rfl
  · exact h _

/-- Two tables with the same lookups present the same cache. -/
theorem chainResolved_congr {table' : games.ChainTable}
    (h : ∀ key, table'.lookup key = table.lookup key) :
    games.chainResolved table' own prefixCache = games.chainResolved table own prefixCache := by
  simp only [chainResolved, chainPoint, games.chainContext_congr h]

variable {games} in
/-- Two tables with the same lookups keep the same invariant. -/
theorem ChainInvariant.congr {table' : games.ChainTable}
    (h : ∀ key, table'.lookup key = table.lookup key)
    (hinv : games.ChainInvariant table own prefixCache) :
    games.ChainInvariant table' own prefixCache := by
  have hc := games.chainContext_congr h
  have hp : games.chainPoint table' = games.chainPoint table := by
    funext query
    simp only [chainPoint, hc]
  refine ⟨fun round context message challenge hcached => ?_, fun key value hl => ?_,
    fun query hown => ?_, fun round context message hcached => ?_⟩
  · rw [h]
    exact hinv.lookup_of_cached round context message challenge hcached
  · rw [h] at hl
    exact hinv.cached_of_lookup key value hl
  · rw [hp]
    exact hinv.own_unplaced query hown
  · rw [hc]
    exact hinv.cached_placed round context message hcached

variable {games} in
/-- Entering an answer the prefix cache already holds leaves the table's lookups unchanged. -/
theorem ChainInvariant.lookup_cons_cached (hinv : games.ChainInvariant table own prefixCache)
    {round : Fin rounds} {context : games.Context round.castSucc} {message : games.Message round}
    {challenge : games.Challenge round}
    (hcached : prefixCache ⟨round, context, message⟩ = some challenge) (key : games.ChainKey) :
    ((.inr ⟨round, challenge⟩, ⟨round.succ, games.extend round context message challenge⟩) ::
      table).lookup key = table.lookup key := by
  by_cases hk : key = .inr ⟨round, challenge⟩
  · subst hk
    rw [List.lookup_cons, beq_self_eq_true, hinv.lookup_of_cached _ _ _ _ hcached]
  · exact games.lookup_cons_of_ne hk

variable [DecidableEq games.ChainQuery]

variable {games} in
/-- **A query the translator answers itself**: a chained query it cannot place, answered by a
new entry of its own cache, keeps the invariant and adds the answer to the presented cache. -/
theorem ChainInvariant.own_cacheQuery (hinv : games.ChainInvariant table own prefixCache)
    {query : games.ChainQuery} (hpoint : games.chainPoint table query = none)
    (challenge : games.Challenge query.1) :
    games.chainResolved table (own.cacheQuery query challenge) prefixCache =
        (games.chainResolved table own prefixCache).cacheQuery query challenge ∧
      games.ChainInvariant table (own.cacheQuery query challenge) prefixCache := by
  refine ⟨?_, ⟨hinv.lookup_of_cached, hinv.cached_of_lookup, fun query' h => ?_,
    hinv.cached_placed⟩⟩
  · ext1 query'
    by_cases hq : query' = query
    · subst hq
      rw [games.chainResolved_of_chainPoint_none hpoint, QueryCache.cacheQuery_self,
        QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ hq]
      rcases hp : games.chainPoint table query' with _ | context
      · rw [games.chainResolved_of_chainPoint_none hp, games.chainResolved_of_chainPoint_none hp,
          QueryCache.cacheQuery_of_ne _ _ hq]
      · rw [games.chainResolved_of_chainPoint_some hp, games.chainResolved_of_chainPoint_some hp]
  · by_cases hq : query' = query
    · subst hq
      exact hpoint
    · rw [QueryCache.cacheQuery_of_ne _ _ hq] at h
      exact hinv.own_unplaced query' h

end repeated

/-- The states of the two runs are related when the translator and the prefix oracle present the
chained oracle's cache and keep the invariant. -/
@[expose] def ChainRelated (flagged : games.chainSpec.QueryCache × Bool)
    (translated : (games.ChainTable × games.chainSpec.QueryCache) × games.fsSpec.QueryCache) :
    Prop :=
  flagged.1 = games.chainResolved translated.1.1 translated.1.2 translated.2 ∧
    games.ChainInvariant translated.1.1 translated.1.2 translated.2

/-- The empty table and caches present the empty cache and keep the invariant. -/
theorem chainRelated_empty :
    games.ChainRelated (∅, false) (([], ∅), ∅) := by
  refine ⟨?_, ⟨fun _ _ _ _ h => by simp at h, fun _ _ h => by simp at h,
    fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩⟩
  ext1 query
  rcases h : games.chainPoint [] query with _ | context
  · rw [games.chainResolved_of_chainPoint_none h]
  · rw [games.chainResolved_of_chainPoint_some h]
    rfl

variable [DecidableEq games.ChainQuery] [DecidableEq games.FSQuery]

/-! ## The coupling up to a collision -/

/-- The translator run against the prefix random oracle, as one handler on the table, the
translator's cache and the prefix cache. -/
@[expose] def chainRomImpl :
    QueryImpl (unifSpec + games.chainSpec)
      (StateT ((games.ChainTable × games.chainSpec.QueryCache) × games.fsSpec.QueryCache)
        ProbComp) :=
  (games.fsSpec.romImpl.mapStateTBase games.chainTranslate).flattenStateT

/-- **One query of the coupling.** From related states with the flag unset, one query to the
flagged chained oracle and to the translated prefix oracle can be coupled so that the flag is
set, or the answers agree and the states stay related. -/
theorem relTriple_chainFlagImpl_chainRomImpl
    (hextend : ∀ round context message challenge context' message' challenge',
      games.extend round context message challenge =
        games.extend round context' message' challenge' → challenge = challenge')
    (t : (unifSpec + games.chainSpec).Domain)
    (flagged : games.chainSpec.QueryCache × Bool)
    (translated : (games.ChainTable × games.chainSpec.QueryCache) × games.fsSpec.QueryCache)
    (hR : games.ChainRelated flagged translated) (hb : ¬ flagged.2 = true) :
    RelTriple ((games.chainFlagImpl t).run flagged) ((games.chainRomImpl t).run translated)
      (fun p₁ p₂ => p₁.2.2 = true ∨ (p₁.1 = p₂.1 ∧ games.ChainRelated p₁.2 p₂.2)) := by
  obtain ⟨cache, flag⟩ := flagged
  obtain ⟨⟨table, own⟩, prefixCache⟩ := translated
  obtain ⟨rfl, hinv⟩ := hR
  simp only [Bool.not_eq_true] at hb
  subst hb
  rcases t with n | ⟨round, key, message⟩
  · have hr : (games.chainRomImpl (.inl n)).run ((table, own), prefixCache) =
        (fun x => (x, ((table, own), prefixCache))) <$>
          (query (spec := unifSpec) n : ProbComp _) := by
      simp only [chainRomImpl, QueryImpl.flattenStateT_mapStateTBase_apply_run,
        chainTranslate_apply,
        StateT.run_mk, simulateQ_map, StateT.run_map, simulateQ_HasQuery_query, Functor.map_map]
      rw [OracleSpec.romImpl, QueryImpl.add_apply_inl, unifFwdImpl, QueryImpl.liftTarget_apply,
        StateT.run_liftM, bind_pure_comp, Functor.map_map]
      rfl
    rw [hr]
    exact relTriple_map (relTriple_refl_of_mem_support _ fun _ _ => Or.inr ⟨rfl, rfl, hinv⟩)
  have hr : (games.chainRomImpl (.inr ⟨round, key, message⟩)).run ((table, own), prefixCache) =
      (fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ games.fsSpec.romImpl
        ((games.chainTranslate (.inr ⟨round, key, message⟩)).run (table, own))).run prefixCache :=
    rfl
  rw [hr]
  rcases hp : games.chainPoint table ⟨round, key, message⟩ with _ | context
  · have hc := games.chainResolved_of_chainPoint_none (own := own) (prefixCache := prefixCache) hp
    rcases hm : own ⟨round, key, message⟩ with _ | challenge
    · simp only [chainFlagImpl, chainTranslate_apply, StateT.run_mk, hp, hm, hc, simulateQ_map,
        StateT.run_map, OracleSpec.romImpl, roSim.run_liftM, Functor.map_map]
      refine relTriple_map (relTriple_refl_of_mem_support _ fun challenge _ => Or.inr ⟨rfl, ?_⟩)
      obtain ⟨h1, h2⟩ := hinv.own_cacheQuery hp challenge
      exact ⟨h1.symm, h2⟩
    · simp only [chainFlagImpl, chainTranslate_apply, StateT.run_mk, hp, hm, hc, simulateQ_pure,
        StateT.run_pure, map_pure]
      exact relTriple_pure_pure (Or.inr ⟨rfl, rfl, hinv⟩)
  · have hc := games.chainResolved_of_chainPoint_some (own := own) (prefixCache := prefixCache) hp
    rcases hpc : prefixCache ⟨round, context, message⟩ with _ | challenge
    · simp only [chainFlagImpl, chainTranslate_apply, StateT.run_mk, hp, hpc, hc, simulateQ_map,
        StateT.run_map, Functor.map_map, simulateQ_HasQuery_query, OracleSpec.romImpl,
        QueryImpl.add_apply_inr, randomOracle.run_eq, bind_pure_comp]
      refine relTriple_map (relTriple_refl_of_mem_support _ fun challenge _ => ?_)
      by_cases hcol : games.ChainCollision (games.chainResolved table own prefixCache)
          ⟨round, key, message⟩ challenge
      · exact Or.inl (by simp [hcol])
      · refine Or.inr ⟨rfl, ?_, hinv.forward hp hpc hcol⟩
        exact (hinv.chainResolved_forward hextend hp hcol).symm
    · simp only [chainFlagImpl, chainTranslate_apply, StateT.run_mk, hp, hpc, hc, simulateQ_map,
        StateT.run_map, simulateQ_HasQuery_query, OracleSpec.romImpl,
        QueryImpl.add_apply_inr, randomOracle.run_eq, map_pure]
      have hl := hinv.lookup_cons_cached hpc
      exact relTriple_pure_pure (Or.inr ⟨rfl, (games.chainResolved_congr hl).symm, hinv.congr hl⟩)

/-! ## The chained extraction experiment -/

section collision

variable {β : ℝ≥0∞}
  (hpoint : ∀ (round : Fin rounds) (challenge : games.Challenge round),
    Pr{let u ← games.sampleChallenge round}[u = challenge] ≤ β)

include hpoint in
/-- **Any run against the chained oracle**, up to a collision, is the translator's run against
the prefix oracle. Let the extended context determine the challenge that extended it, and let
every challenge value have probability at most `β`. For a computation that makes at most `q`
chained queries, an event of its output under the chained random oracle is at most as likely as
under `chainTranslate` against the prefix random oracle, from the empty table and caches, plus
`q * β + q ^ 2 * (2 * β)`. -/
theorem prEvent_run_chainRomImpl_le
    (hextend : ∀ round context message challenge context' message' challenge',
      games.extend round context message challenge =
        games.extend round context' message' challenge' → challenge = challenge')
    {α : Type} (oa : OracleComp (unifSpec + games.chainSpec) α) {q : ℕ}
    (hq : oa.IsQueryBoundP (fun t => t.isRight = true) q) (event : α → Prop) :
    Pr{let z ← (simulateQ games.chainSpec.romImpl oa).run ∅}[event z.1] ≤
      Pr{let z ← (simulateQ games.fsSpec.romImpl
          ((simulateQ games.chainTranslate oa).run ([], ∅))).run ∅}[event z.1.1] +
        ((q : ℝ≥0∞) * β + (q : ℝ≥0∞) * (q : ℝ≥0∞) * (2 * β)) := by
  -- The chained random oracle is the flagged one with the flag forgotten.
  have hflag : (simulateQ games.chainSpec.romImpl oa).run ∅ =
      Prod.map id Prod.fst <$> (simulateQ games.chainFlagImpl oa).run (∅, false) :=
    (map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst games.map_run_chainFlagImpl oa
      (∅, false)).symm
  -- Up to a collision, the flagged oracle is the translator against the prefix oracle.
  have hcouple := prEvent_simulateQ_run_le_add_prEvent_bad games.chainFlagImpl games.chainRomImpl
    games.ChainRelated (fun s => s.2 = true) oa
    (fun t s₁ s₂ hR hb => games.relTriple_chainFlagImpl_chainRomImpl hextend t s₁ s₂ hR hb)
    (fun t s hb z hz => games.chainFlagImpl_flag_mono t s hb z hz) (∅, false) (([], ∅), ∅)
    (Or.inr games.chainRelated_empty) event
  have hmap : Pr{let z ← (simulateQ games.chainRomImpl oa).run (([], ∅), ∅)}[event z.1] =
      Pr{let z ← (simulateQ games.fsSpec.romImpl ((simulateQ games.chainTranslate oa).run
        ([], ∅))).run ∅}[event z.1.1] := by
    rw [simulateQ_mapStateTBase_run_eq_map_flattenStateT games.fsSpec.romImpl
      games.chainTranslate oa ([], ∅) ∅, prEvent_map]
    rfl
  calc Pr{let z ← (simulateQ games.chainSpec.romImpl oa).run ∅}[event z.1]
      = Pr{let z ← (simulateQ games.chainFlagImpl oa).run (∅, false)}[event z.1] := by
        rw [hflag, prEvent_map]
        rfl
    _ ≤ _ := hcouple
    _ ≤ _ := add_le_add hmap.le (games.prEvent_chainFlagImpl_flag_le hpoint oa hq)

variable [∀ context message, Decidable (games.rejects context message)]

/-- The translated chained verifier, against the prefix oracle, is the prefix verifier: their
runs are coupled with equal verdicts, candidates and prefix caches. -/
theorem relTriple_fsChainVerifyTrace_translate (input : games.Statement)
    (proof : games.FSProof) (table : games.ChainTable) (cache : games.chainSpec.QueryCache)
    (prefixCache : games.fsSpec.QueryCache) :
    RelTriple ((simulateQ games.fsSpec.romImpl ((simulateQ games.chainTranslate
        (games.fsChainVerifyTrace input proof)).run (table, cache))).run prefixCache)
      ((simulateQ games.fsSpec.romImpl (games.fsVerifyTrace input proof)).run prefixCache)
      (fun l r => l.1.1 = r.1 ∧ l.2 = r.2) := by
  simp only [fsChainVerifyTrace, fsVerifyTrace, simulateQ_bind, StateT.run_bind, simulateQ_pure,
    StateT.run_pure]
  refine relTriple_bind (games.relTriple_fsChainTrace_translate input proof.messages rounds le_rfl
    table cache prefixCache) fun l r ⟨hctx, hwit, hcache, _⟩ => ?_
  refine relTriple_pure_pure ⟨?_, hcache⟩
  simp only [hctx, hwit]

include hpoint in
/-- **Chained hashing reduces to prefix hashing.** Let the extended context determine the
challenge that extended it, and let every challenge value have probability at most `β`. For an
adversary against the chained oracle that makes at most `q` chained queries, an event of the
statement, verdict and candidates of the chained extraction experiment is at most as likely as
in the prefix experiment of the translated adversary `chainAdversary`, plus
`(q + rounds) * β + (q + rounds) ^ 2 * (2 * β)`, the probability of a collision among the
challenges. -/
theorem prEvent_fsChainExtractionRun_le
    (hextend : ∀ round context message challenge context' message' challenge',
      games.extend round context message challenge =
        games.extend round context' message' challenge' → challenge = challenge')
    (adversary : OracleComp (unifSpec + games.chainSpec) (games.Statement × games.FSProof))
    {q : ℕ} (hq : adversary.IsQueryBoundP (fun t => t.isRight = true) q)
    (event : games.Statement × Bool × List games.Witness → Prop) :
    Pr{let z ← games.fsChainExtractionRun adversary}[event z.1] ≤
      Pr{let z ← games.fsExtractionRun (games.chainAdversary adversary)}[event z.1] +
        (((q + rounds : ℕ) : ℝ≥0∞) * β +
          ((q + rounds : ℕ) : ℝ≥0∞) * ((q + rounds : ℕ) : ℝ≥0∞) * (2 * β)) := by
  set oa : OracleComp (unifSpec + games.chainSpec)
      (games.Statement × Bool × List games.Witness) := do
    let (input, proof) ← adversary
    let verdict ← games.fsChainVerifyTrace input proof
    return (input, verdict) with hoa
  have hbound : oa.IsQueryBoundP (fun t => t.isRight = true) (q + rounds) :=
    isQueryBoundP_bind hq fun x _ => by
      exact isQueryBoundP_bind (m := 0)
        (isQueryBoundP_bind (m := 0) (games.isQueryBoundP_fsChainTrace x.1 x.2.messages rounds
          le_rfl) fun _ _ => by simp) fun _ _ => by simp
  -- The translator against the prefix oracle is the prefix experiment of the translated
  -- adversary.
  have htranslate : Pr{let z ← (simulateQ games.fsSpec.romImpl
      ((simulateQ games.chainTranslate oa).run ([], ∅))).run ∅}[event z.1.1] ≤
      Pr{let z ← games.fsExtractionRun (games.chainAdversary adversary)}[event z.1] := by
    refine prEvent_le_of_relTriple ?_ (R := fun l r => l.1.1 = r.1) fun l r h hl => h ▸ hl
    simp only [hoa, fsExtractionRun, chainAdversary, simulateQ_bind, StateT.run_bind,
      bind_map_left]
    refine relTriple_bind (relTriple_refl _) fun p p' (hp : p = p') => ?_
    subst hp
    refine relTriple_bind (games.relTriple_fsChainVerifyTrace_translate _ _ _ _ _)
      fun l r ⟨hverdict, hcache⟩ => ?_
    simp only [simulateQ_pure, StateT.run_pure]
    exact relTriple_pure_pure (by simp [hverdict])
  exact (games.prEvent_run_chainRomImpl_le hpoint hextend oa hbound event).trans
    (add_le_add htranslate le_rfl)

omit [DecidableEq games.ChainKey] [DecidableEq games.FSQuery] in
include hpoint in
/-- **Fiat–Shamir with chained hashing, from round-by-round knowledge.** Under the hypotheses of
`prEvent_fsExtractionRun_le` and of `prEvent_fsChainExtractionRun_le`, the chained verifier
accepts a statement whose initial context is doomed while no candidate along the forged
transcript is a witness with probability at most `(q + rounds) * ⨆ round, error round` plus the
collision term. -/
theorem prEvent_fsChainExtractionRun_not_relation_le (error : Fin rounds → ℝ≥0∞)
    (hterminal : games.TerminalCondition)
    (hround : ∀ round (context : games.Context round.castSucc) (message : games.Message round),
      games.doomed round.castSucc context →
        Pr{let challenge ← games.sampleChallenge round}[games.escapeEvent round context message
          challenge ∧ ¬ games.relation (games.statement round.castSucc context)
            (games.extract round context message)] ≤ error round)
    (hextend : ∀ round context message challenge context' message' challenge',
      games.extend round context message challenge =
        games.extend round context' message' challenge' → challenge = challenge')
    (adversary : OracleComp (unifSpec + games.chainSpec) (games.Statement × games.FSProof))
    {q : ℕ} (hq : adversary.IsQueryBoundP (fun t => t.isRight = true) q) :
    Pr{let z ← games.fsChainExtractionRun adversary}[
      games.doomed 0 (games.initialContext z.1.1) ∧ z.1.2.1 = true ∧
        ∀ w ∈ z.1.2.2, ¬ games.relation z.1.1 w] ≤
      ((q + rounds : ℕ) : ℝ≥0∞) * (⨆ round, error round) +
        (((q + rounds : ℕ) : ℝ≥0∞) * β +
          ((q + rounds : ℕ) : ℝ≥0∞) * ((q + rounds : ℕ) : ℝ≥0∞) * (2 * β)) := by
  classical
  exact (games.prEvent_fsChainExtractionRun_le hpoint hextend adversary hq fun x =>
    games.doomed 0 (games.initialContext x.1) ∧ x.2.1 = true ∧
      ∀ w ∈ x.2.2, ¬ games.relation x.1 w).trans
    (add_le_add (games.prEvent_fsExtractionRun_le error hterminal hround _
      (games.isQueryBoundP_chainAdversary adversary hq)) le_rfl)

end collision

end RoundByRound.KnowledgeExtractionFamily
