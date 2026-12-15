/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Hall
-/

module

public import VCVio.CryptoFoundations.RoundByRound
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer

/-!
# Fiat–Shamir for multi-round public-coin protocols

This module applies the Fiat–Shamir transform to a multi-round public-coin protocol described by
a `RoundByRound.KnowledgeExtractionFamily`, and bounds the soundness and the straight-line
knowledge error of the transform in the random-oracle model by the protocol's round-by-round
errors.

The transform replaces the verifier's challenge at a round by a random-oracle answer at the round,
the context before the round (the statement with every earlier message and challenge) and the
prover's message of the round. A non-interactive proof `FSProof` is a message for every round and
a final message. The verifier `fsVerify` walks through the rounds, querying the random oracle for
each challenge, and accepts unless the terminal context and final message are rejected. At every
round the walk also records the protocol's candidate witness `extract round context message`.

The random oracle is `OracleSpec.romImpl` of `fsSpec`: the lazily sampled
`OracleSpec.randomOracle` on `fsSpec`, beside private uniform sampling. `fsExtractionRun adversary`
runs an adversary that outputs a statement and a proof, then the verifier on its output, against
one shared oracle from the empty cache.

The proof is a bad-cached-answer argument (Canetti et al., *Fiat–Shamir: from practice to
theory*, STOC 2019; Block, Garreta, Tiwari and Zając, ePrint 2023/1256, Theorem 1.2). A cached
answer is bad (`FSBad`) when its query's context is doomed, the answer lets the next context escape
the doomed set, and the candidate witness at that context and message is not valid. A run whose
final cache has no bad answer keeps the verifier's contexts doomed until a valid candidate
appears, and a doomed terminal context is rejected. Each fresh answer is bad with probability at
most the round's error, so a run with `q + rounds` random-oracle queries, the adversary's `q` and
the verifier's `rounds`, has a bad answer with probability at most
`(q + rounds) * ⨆ round, error round` (`OracleComp.prEvent_run_hasBadAnswer_le`).

## Main definitions

* `FSQuery`, `fsSpec`: the random oracle's queries (a round, a context and a message) and the
  challenge type it answers at each.
* `FSProof`: a non-interactive proof.
* `fsTrace`, `fsVerifyTrace`, `fsVerify`: the verifier's walk, its verdict with the candidate
  witnesses, and its verdict.
* `fsExtractionRun`: the adversary and the verifier against the lazily sampled random oracle.
* `fsExtractor`: the straight-line extractor, which returns the first valid candidate witness of
  the verifier's walk on the adversary's proof.

## Main statements

* `prEvent_fsExtractionRun_le`: if the statement's initial context is doomed, a doomed terminal
  context is rejected, and at a doomed context a fresh challenge escapes while the candidate is
  not valid with probability at most `error round`, the proof is accepted with no valid candidate
  with probability at most `(q + rounds) * ⨆ round, error round`.
* `prEvent_fsExtractionRun_le_of_extensionalConditions`: the same bound under the extensional
  round-by-round knowledge conditions `ExtensionalConditions error`.
* `prEvent_fsVerify_le_fsExtractor_add`: the probability of acceptance is at most the probability
  that `fsExtractor` returns a valid witness plus `(q + rounds) * ⨆ round, error round`.
* `prEvent_fsVerify_not_mem_le`: round-by-round soundness bounds the probability that a false
  statement is accepted by `(q + rounds) * ⨆ round, error round`.

## Scope

The random oracle is queried on whole contexts, so each challenge is bound to the statement and
the complete transcript before it. Schemes that chain hashes, deriving a challenge from the
previous digest and the new message, need a further collision argument to reach this form. The
bounds concern the transform's soundness and knowledge; zero knowledge and signing-query
simulation are not treated here. Like `RoundByRound.KnowledgeExtractionFamily`, the extractor
carries no running-time bound: it evaluates `extract` at the `rounds` contexts of the verifier's
walk and tests the relation.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace RoundByRound.KnowledgeExtractionFamily

variable {rounds : ℕ} (games : KnowledgeExtractionFamily rounds)

/-- A random-oracle query of the Fiat–Shamir transform: a round, the context before the round
and the prover's message of the round. -/
abbrev FSQuery : Type :=
  (round : Fin rounds) × games.Context round.castSucc × games.Message round

/-- The random oracle of the Fiat–Shamir transform: a query at a round answers a challenge of
that round. -/
@[expose, reducible] def fsSpec : OracleSpec games.FSQuery := fun query => games.Challenge query.1

/-- A non-interactive proof: a prover message for every round and a final message. -/
structure FSProof where
  /-- The prover's message at each round. -/
  messages : (round : Fin rounds) → games.Message round
  /-- The final prover message. -/
  final : games.FinalMessage

/-- The extraction clause bounds, at every doomed context, the probability that a fresh
challenge escapes while the extractor's candidate is not a witness. -/
theorem prEvent_escape_and_not_relation_le {error : Fin rounds → ℝ≥0∞}
    (hextract : games.ExtractionCondition error) (round : Fin rounds)
    (context : games.Context round.castSucc) (message : games.Message round)
    (hdoomed : games.doomed round.castSucc context) :
    Pr{let challenge ← games.sampleChallenge round}[
      games.escapeEvent round context message challenge ∧
        ¬ games.relation (games.statement round.castSucc context)
          (games.extract round context message)] ≤ error round := by
  by_cases hrel : games.relation (games.statement round.castSucc context)
      (games.extract round context message)
  · exact le_trans (prEvent_mono_of_support _ _ (fun _ => False)
      fun _ _ h => h.2 hrel) (by simp)
  · exact le_trans (prEvent_mono_of_support _ _ _ fun _ _ h => h.1)
      (not_lt.mp fun hlt => hrel (hextract round context message hdoomed hlt))

/-- The verifier's walk through the first `stage` rounds: each challenge is the random oracle's
answer at the round, the context so far and the round's message. The walk returns the context
after `stage` rounds and the extractor's candidate witnesses at the rounds it walked through. -/
@[expose] def fsTrace (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round) :
    (stage : ℕ) → (h : stage ≤ rounds) →
      OracleComp (unifSpec + games.fsSpec)
        (games.Context ⟨stage, by omega⟩ × List games.Witness)
  | 0, _ => pure (games.initialContext input, [])
  | stage + 1, h => do
      let trace ← fsTrace input messages stage (by omega)
      let round : Fin rounds := ⟨stage, by omega⟩
      let challenge ← query (spec := unifSpec + games.fsSpec)
        (Sum.inr ⟨round, trace.1, messages round⟩)
      return (games.extend round trace.1 (messages round) challenge,
        games.extract round trace.1 (messages round) :: trace.2)

/-- The verifier's walk through `stage` rounds makes `stage` random-oracle queries. -/
theorem isQueryBoundP_fsTrace (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round) :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      IsQueryBoundP (games.fsTrace input messages stage h) (fun t => t.isRight = true) stage
  | 0, _ => by simp [fsTrace]
  | stage + 1, h => by
    simp only [fsTrace]
    refine isQueryBoundP_bind (isQueryBoundP_fsTrace input messages stage (by omega))
      fun _ _ => ?_
    exact isQueryBoundP_bind (n := 1) (m := 0)
      ((isQueryBoundP_query_iff _ (Sum.inr _) 1).2 fun _ => Nat.one_pos) fun _ _ => by simp

/-- The random oracle answers a query at a round with that round's uniform challenge sampler. -/
@[expose, instance_reducible] def fsSpec.sampleable (query : games.FSQuery) :
    SampleableType (games.fsSpec.Range query) :=
  games.challengeSampleable query.1

attribute [local instance] fsSpec.sampleable

variable [DecidableEq games.FSQuery]

/-- A cached challenge that the extractor cannot account for: the context before the round is
doomed, the challenge lets the next context escape the doomed set, and the extractor's candidate
at that context and message is not a witness. -/
@[expose] def FSBad (query : games.FSQuery) (challenge : games.fsSpec.Range query) : Prop :=
  games.doomed query.1.castSucc query.2.1 ∧
    games.escapeEvent query.1 query.2.1 query.2.2 challenge ∧
    ¬ games.relation (games.statement query.1.castSucc query.2.1)
      (games.extract query.1 query.2.1 query.2.2)

/-- One random-oracle query only extends the cache, and the final cache holds its answer. -/
theorem le_and_eq_some_of_mem_support_run_query (query : games.FSQuery)
    {cache : games.fsSpec.QueryCache} {z : games.Challenge query.1 × games.fsSpec.QueryCache}
    (hz : z ∈ support ((simulateQ games.fsSpec.romImpl
      (liftM ((unifSpec + games.fsSpec).query (Sum.inr query)))).run cache)) :
    cache ≤ z.2 ∧ z.2 query = some z.1 := by
  rw [simulateQ_spec_query, QueryImpl.add_apply_inr] at hz
  rcases hc : cache query with _ | u
  · rw [QueryImpl.withCaching_run_none _ hc, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨QueryCache.le_cacheQuery cache hc, QueryCache.cacheQuery_self _ _ _⟩
  · rw [QueryImpl.withCaching_run_some _ hc] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨le_rfl, hc⟩

/-- Along the verifier's walk, from a doomed initial context, every context keeps the input
statement, and it is doomed unless a candidate witness is valid, as long as a later cache holds
no unaccounted challenge. -/
theorem fsTrace_invariant (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (hinit : games.doomed 0 (games.initialContext input)) :
    ∀ (stage : ℕ) (h : stage ≤ rounds) (cache : games.fsSpec.QueryCache)
      (z : (games.Context ⟨stage, by omega⟩ × List games.Witness) × games.fsSpec.QueryCache),
      z ∈ support ((simulateQ games.fsSpec.romImpl
        (games.fsTrace input messages stage h)).run cache) →
      ∀ final : games.fsSpec.QueryCache, z.2 ≤ final → ¬ final.HasBadAnswer games.FSBad →
        cache ≤ z.2 ∧ games.statement ⟨stage, by omega⟩ z.1.1 = input ∧
          (games.doomed ⟨stage, by omega⟩ z.1.1 ∨ ∃ w ∈ z.1.2, games.relation input w)
  | 0, h, cache, z, hz, final, hle, hgood => by
    simp only [fsTrace, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨le_rfl, games.statement_initial input, Or.inl hinit⟩
  | stage + 1, h, cache, z, hz, final, hle, hgood => by
    simp only [fsTrace, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, x, hx, rfl⟩ := hz
    obtain ⟨hcx, hxq⟩ := games.le_and_eq_some_of_mem_support_run_query _ hx
    obtain ⟨hcy, hstmt, hdoom⟩ :=
      fsTrace_invariant input messages hinit stage (by omega) cache y hy final
        (le_trans hcx hle) hgood
    refine ⟨le_trans hcy hcx, ?_, ?_⟩
    · exact (games.statement_extend ⟨stage, by omega⟩ y.1.1 _ _).trans hstmt
    · rcases hdoom with hdoom | ⟨w, hw, hrel⟩
      · by_cases hesc :
            games.escapeEvent ⟨stage, by omega⟩ y.1.1 (messages ⟨stage, by omega⟩) x.1
        · by_cases hrel : games.relation input
              (games.extract ⟨stage, by omega⟩ y.1.1 (messages ⟨stage, by omega⟩))
          · exact Or.inr ⟨_, List.mem_cons_self .., hrel⟩
          · exact absurd ⟨_, _, hle hxq, hdoom, hesc, hstmt ▸ hrel⟩ hgood
        · exact Or.inl (not_not.mp hesc)
      · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, hrel⟩

variable [∀ context message, Decidable (games.rejects context message)]

/-- The Fiat–Shamir verifier: walk through every round, then accept unless the final context
and final message are rejected. It also returns the extractor's candidate witnesses. -/
@[expose] def fsVerifyTrace (input : games.Statement) (proof : games.FSProof) :
    OracleComp (unifSpec + games.fsSpec) (Bool × List games.Witness) := do
  let trace ← games.fsTrace input proof.messages rounds le_rfl
  return (!decide (games.rejects trace.1 proof.final), trace.2)

/-- The Fiat–Shamir verifier. -/
@[expose] def fsVerify (input : games.Statement) (proof : games.FSProof) :
    OracleComp (unifSpec + games.fsSpec) Bool :=
  Prod.fst <$> games.fsVerifyTrace input proof

/-- **The extraction experiment of the transform.** It runs the adversary against the lazily
sampled random oracle from the empty cache, then the verifier on the adversary's statement and
proof with the same oracle, and returns the statement, the verdict of `fsVerify`, the candidate
witnesses at the forged transcript's contexts, and the final cache. -/
@[expose] def fsExtractionRun
    (adversary : OracleComp (unifSpec + games.fsSpec) (games.Statement × games.FSProof)) :
    ProbComp ((games.Statement × Bool × List games.Witness) × games.fsSpec.QueryCache) :=
  (simulateQ games.fsSpec.romImpl (do
    let (input, proof) ← adversary
    let verdict ← games.fsVerifyTrace input proof
    return (input, verdict))).run ∅

/-- **Fiat–Shamir from round-by-round knowledge, straight-line.** Let `adversary` make at most
`q` random-oracle queries and output a statement and a proof. If the statement's initial context
is doomed, every doomed terminal context is rejected, and at every round the probability that a
fresh challenge escapes a doomed context while the extractor's candidate there fails is at most
`error round`, then the verifier accepts while none of the candidate witnesses at the forged
transcript's contexts is valid with probability at most `(q + rounds) * ⨆ round, error round`. -/
theorem prEvent_fsExtractionRun_le (error : Fin rounds → ℝ≥0∞)
    (hterminal : games.TerminalCondition)
    (hround : ∀ round (context : games.Context round.castSucc) (message : games.Message round),
      games.doomed round.castSucc context →
        Pr{let challenge ← games.sampleChallenge round}[games.escapeEvent round context message
          challenge ∧ ¬ games.relation (games.statement round.castSucc context)
            (games.extract round context message)] ≤ error round)
    (adversary : OracleComp (unifSpec + games.fsSpec) (games.Statement × games.FSProof))
    {q : ℕ} (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    Pr{let z ← games.fsExtractionRun adversary}[
      games.doomed 0 (games.initialContext z.1.1) ∧ z.1.2.1 = true ∧
        ∀ w ∈ z.1.2.2, ¬ games.relation z.1.1 w] ≤
      ((q + rounds : ℕ) : ℝ≥0∞) * ⨆ round, error round := by
  have hbound : IsQueryBoundP (do
      let (input, proof) ← adversary
      let verdict ← games.fsVerifyTrace input proof
      return (input, verdict)) (fun t => t.isRight = true) (q + rounds) :=
    isQueryBoundP_bind hq fun x _ => by
      exact isQueryBoundP_bind (m := 0)
        (isQueryBoundP_bind (m := 0) (games.isQueryBoundP_fsTrace x.1 x.2.messages rounds le_rfl)
          fun _ _ => by simp) fun _ _ => by simp
  have hbad : ∀ query : games.FSQuery,
      Pr{let u ← ($ᵗ games.fsSpec.Range query : ProbComp (games.fsSpec.Range query))}[
        games.FSBad query u] ≤ error query.1 := by
    rintro ⟨round, context, message⟩
    by_cases hd : games.doomed round.castSucc context
    · exact le_trans (prEvent_mono_of_support (games.sampleChallenge round) _ _
        fun u _ (hu : games.FSBad ⟨round, context, message⟩ u) => ⟨hu.2.1, hu.2.2⟩)
        (hround round context message hd)
    · exact le_trans (prEvent_mono_of_support (games.sampleChallenge round) _ (fun _ => False)
        fun u _ (hu : games.FSBad ⟨round, context, message⟩ u) => hd hu.1) (by simp)
  refine le_trans (prEvent_mono_of_support _ _ _ fun z hz hev => ?_)
    ((prEvent_run_hasBadAnswer_le games.FSBad (fun query => error query.1) hbad _ hbound).trans
      (by gcongr; exact iSup_le fun query => le_iSup error query.1))
  by_contra hgood
  obtain ⟨hinit, hacc, hnone⟩ := hev
  simp only [fsExtractionRun, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, -, hz⟩ := hz
  simp only [fsVerifyTrace, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hz
  obtain ⟨-, -, hdoom⟩ := games.fsTrace_invariant y.1.1 y.1.2.messages hinit rounds le_rfl
    y.2 t ht t.2 le_rfl hgood
  rcases hdoom with hdoom | ⟨w, hw, hrel⟩
  · simp [hterminal _ _ hdoom] at hacc
  · exact hnone w hw hrel

/-- **Fiat–Shamir from generalized round-by-round knowledge (Block, Garreta, Tiwari and Zając,
Definition 3.12), straight-line.** For a protocol meeting the extensional initial, terminal and
extraction conditions with error `error`, and an adversary making at most `q` random-oracle
queries, the verifier accepts while no candidate witness at the forged transcript's contexts is
valid with probability at most `(q + rounds) * ⨆ round, error round`. -/
theorem prEvent_fsExtractionRun_le_of_extensionalConditions {error : Fin rounds → ℝ≥0∞}
    (hgames : games.ExtensionalConditions error)
    (adversary : OracleComp (unifSpec + games.fsSpec) (games.Statement × games.FSProof))
    {q : ℕ} (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    Pr{let z ← games.fsExtractionRun adversary}[
      z.1.2.1 = true ∧ ∀ w ∈ z.1.2.2, ¬ games.relation z.1.1 w] ≤
      ((q + rounds : ℕ) : ℝ≥0∞) * ⨆ round, error round :=
  le_trans (prEvent_mono_of_support _ _ _ fun z _ h => ⟨hgames.1 z.1.1, h⟩)
    (games.prEvent_fsExtractionRun_le error hgames.2.1
      (fun round context message hdoomed =>
        games.prEvent_escape_and_not_relation_le hgames.2.2 round context message hdoomed)
      adversary hq)

/-- **Fiat–Shamir from round-by-round soundness.** Let every false statement (outside
`language`) have a doomed initial context, let every doomed terminal context be rejected, and let
a fresh challenge escape a doomed context at `round` with probability at most `error round`. If
the relation only holds of statements in `language`, an adversary making at most `q`
random-oracle queries outputs a false statement with an accepted proof with probability at most
`(q + rounds) * ⨆ round, error round`. -/
theorem prEvent_fsVerify_not_mem_le (language : games.Statement → Prop)
    (error : Fin rounds → ℝ≥0∞)
    (hinitial : ∀ input, ¬ language input → games.doomed 0 (games.initialContext input))
    (hterminal : games.TerminalCondition)
    (hround : ∀ round (context : games.Context round.castSucc) (message : games.Message round),
      games.doomed round.castSucc context →
        Pr{let challenge ← games.sampleChallenge round}[games.escapeEvent round context message
          challenge] ≤ error round)
    (hlanguage : ∀ input witness, games.relation input witness → language input)
    (adversary : OracleComp (unifSpec + games.fsSpec) (games.Statement × games.FSProof))
    {q : ℕ} (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    Pr{let z ← games.fsExtractionRun adversary}[¬ language z.1.1 ∧ z.1.2.1 = true] ≤
      ((q + rounds : ℕ) : ℝ≥0∞) * ⨆ round, error round :=
  le_trans (prEvent_mono_of_support _ _ _ fun _ _ h =>
      ⟨hinitial _ h.1, h.2, fun w _ hw => h.1 (hlanguage _ w hw)⟩)
    (games.prEvent_fsExtractionRun_le error hterminal
      (fun round context message hdoomed => le_trans
        (prEvent_mono_of_support _ _ _ fun _ _ h => h.1) (hround round context message hdoomed))
      adversary hq)

variable [∀ input witness, Decidable (games.relation input witness)]

/-- **The straight-line extractor.** It runs the adversary and the verifier against the lazily
sampled random oracle, and returns the adversary's statement and the first candidate witness at
the forged transcript's contexts that is valid for it, if there is one. -/
@[expose] def fsExtractor
    (adversary : OracleComp (unifSpec + games.fsSpec) (games.Statement × games.FSProof)) :
    ProbComp (games.Statement × Option games.Witness) :=
  (fun z => (z.1.1, z.1.2.2.find? fun w => decide (games.relation z.1.1 w))) <$>
    games.fsExtractionRun adversary

/-- **Fiat–Shamir knowledge soundness, straight-line.** For a protocol meeting the extensional
round-by-round knowledge conditions with error `error`, the probability that an adversary making
at most `q` random-oracle queries has its proof accepted is at most the probability that
`fsExtractor` returns a valid witness for the adversary's statement, plus
`(q + rounds) * ⨆ round, error round`. -/
theorem prEvent_fsVerify_le_fsExtractor_add {error : Fin rounds → ℝ≥0∞}
    (hgames : games.ExtensionalConditions error)
    (adversary : OracleComp (unifSpec + games.fsSpec) (games.Statement × games.FSProof))
    {q : ℕ} (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    Pr{let z ← games.fsExtractionRun adversary}[z.1.2.1 = true] ≤
      Pr{let z ← games.fsExtractor adversary}[∃ w, z.2 = some w ∧ games.relation z.1 w] +
        ((q + rounds : ℕ) : ℝ≥0∞) * ⨆ round, error round := by
  rw [fsExtractor, prEvent_map, add_comm]
  refine le_trans (prEvent_mono_of_support _ _
    (fun z => (z.1.2.1 = true ∧ ∀ w ∈ z.1.2.2, ¬ games.relation z.1.1 w) ∨
      ∃ w, (z.1.2.2.find? fun w => decide (games.relation z.1.1 w)) = some w ∧
        games.relation z.1.1 w) fun z _ hacc => ?_)
    ((prEvent_or_le _ _ _).trans
      (add_le_add (games.prEvent_fsExtractionRun_le_of_extensionalConditions hgames
        adversary hq) le_rfl))
  by_cases h : ∃ w ∈ z.1.2.2, games.relation z.1.1 w
  · obtain ⟨w, hw, hrel⟩ := h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome (p := fun w => decide (games.relation z.1.1 w)) |>.mpr
        ⟨w, hw, decide_eq_true hrel⟩)
    exact Or.inr ⟨v, hv, of_decide_eq_true
      (List.find?_some (p := fun w => decide (games.relation z.1.1 w)) hv)⟩
  · exact Or.inl ⟨hacc, fun w hw hrel => h ⟨w, hw, hrel⟩⟩

end RoundByRound.KnowledgeExtractionFamily
