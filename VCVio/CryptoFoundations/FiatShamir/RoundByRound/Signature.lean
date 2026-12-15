/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Hall
-/

module

public import VCVio.CryptoFoundations.FiatShamir.RoundByRound.Prover
public import VCVio.CryptoFoundations.SignatureAlg
public import VCVio.ProgramLogic.Relational.SimulateQ.StateDependent

/-!
# Multi-round Fiat–Shamir signatures

`fsSignatureAlg` signs a message by running an interactive prover (`FSProver`) for the
statement of the message against the random oracle of the multi-round Fiat–Shamir transform,
and verifies with the transform's verifier `fsVerify`. This file bounds its chosen-message
unforgeability in the random oracle model by a no-message forgery on the transform.

* `fsCmaExperiment`: the chosen-message game with the signing oracle answered by a signer
  that reads and updates the random oracle's cache; `unforgeableAdvantage_fsSignatureAlg`
  identifies it, with the honest signer, with `SignatureAlg.unforgeableAdvantage`.
* `evalDist_fsCmaExperiment_le_sim`: replacing the honest signer with a simulator whose
  transcript is written over the cache costs
  `qS * ζ + (qS * qH + C(qS, 2) * rounds) * (rounds * β)`, by
  `FSProver.measureETVDist_fsSign_le` on each signing query and the expected-resource bound on
  the growing cache.
* `fsNmaForger`: a forger with no signing oracle, which keeps the programmed points in a table
  of its own. Through the union of its table and the random oracle's cache it is the simulated
  game (`map_run_fsNmaRomImpl`). The verifier reads only queries carrying its statement
  (`fst_map_run_fsVerifyTrace_eq`), and the table holds only statements of signed messages, so a
  forgery on a message never signed verifies against the random oracle itself
  (`prEvent_fsCmaSim_le_fsExtractionRun`).
* `unforgeableAdvantage_fsSignatureAlg_le`: the chosen-message advantage is at most the
  probability that `fsExtractionRun` accepts the forger's proof, plus the simulation cost. The
  extraction bounds of `VCVio.CryptoFoundations.FiatShamir.RoundByRound` then bound that
  probability by a witness search, for protocols with round-by-round knowledge.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace RoundByRound.KnowledgeExtractionFamily

variable {rounds : ℕ} {games : KnowledgeExtractionFamily rounds}
variable {SK PK Msg : Type}
variable [DecidableEq games.FSQuery]

attribute [local instance] fsSpec.sampleable

/-! ## The scheme -/

section scheme

variable [∀ round, Inhabited (games.Message round)] [∀ round, Inhabited (games.Challenge round)]
variable [∀ context message, Decidable (games.rejects context message)]

/-- The multi-round Fiat–Shamir signature scheme of the prover `P`: keys from `keygen`, and a
message `msg` under the public key `pk` signed and verified as the statement
`statement pk msg`. -/
@[expose] def fsSignatureAlg (P : games.FSProver SK) (keygen : ProbComp (PK × SK))
    (statement : PK → Msg → games.Statement) :
    SignatureAlg (OracleComp (unifSpec + games.fsSpec)) Msg PK SK games.FSProof where
  keygen := liftM keygen
  sign pk sk msg := P.fsSign (statement pk msg) sk
  verify pk msg proof := games.fsVerify (statement pk msg) proof

end scheme

/-! ## The chosen-message game -/

/-- The state of the chosen-message game: the random oracle's cache and the log of signing
queries. -/
abbrev FSCmaState (games : KnowledgeExtractionFamily rounds) (Msg : Type) : Type :=
  games.fsSpec.QueryCache × QueryLog (Msg →ₒ games.FSProof)

/-- The random oracle and uniform sampling of the chosen-message game. -/
@[expose, simps] def fsCmaOracleImpl :
    QueryImpl (unifSpec + games.fsSpec) (StateT (FSCmaState games Msg × Bool) ProbComp) :=
  ⟨fun t => StateT.mk fun s =>
    (fun z => (z.1, ((z.2, s.1.2), s.2))) <$> (games.fsSpec.romImpl t).run s.1.1⟩

/-- Signing queries answered by a computation `signer` from the cache, logged. -/
@[expose, simps] def fsCmaSignImpl
    (signer : Msg → games.fsSpec.QueryCache → ProbComp (games.FSProof × games.fsSpec.QueryCache)) :
    QueryImpl (Msg →ₒ games.FSProof) (StateT (FSCmaState games Msg × Bool) ProbComp) :=
  ⟨fun msg => StateT.mk fun s =>
    (fun z => (z.1, ((z.2, s.1.2 ++ [⟨msg, z.1⟩]), s.2))) <$> signer msg s.1.1⟩

/-- The chosen-message game's oracles, with signing queries answered by `signer`. -/
@[expose] def fsCmaImpl
    (signer : Msg → games.fsSpec.QueryCache → ProbComp (games.FSProof × games.fsSpec.QueryCache)) :
    QueryImpl ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof))
      (StateT (FSCmaState games Msg × Bool) ProbComp) :=
  fsCmaOracleImpl (games := games) (Msg := Msg) + fsCmaSignImpl signer


open scoped Classical in
/-- The chosen-message experiment with signing queries answered by `signer`: keys from
`keygen`, the adversary `main` against the random oracle and the signer, then the verifier on its
forgery with the same oracle. It returns whether the forgery verifies on a message never signed. -/
@[expose] noncomputable def fsCmaExperiment
    [∀ context message, Decidable (games.rejects context message)]
    (keygen : ProbComp (PK × SK)) (statement : PK → Msg → games.Statement)
    (signer : PK → SK → Msg → games.fsSpec.QueryCache →
      ProbComp (games.FSProof × games.fsSpec.QueryCache))
    (main : PK → OracleComp ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof))
      (Msg × games.FSProof)) : ProbComp Bool := do
  let (pk, sk) ← keygen
  let z ← (simulateQ (fsCmaImpl (signer pk sk)) (main pk)).run ((∅, []), false)
  let verified ← (simulateQ games.fsSpec.romImpl
    (games.fsVerify (statement pk z.1.1) z.1.2)).run' z.2.1.1
  return (!z.2.1.2.wasQueried z.1.1 && verified)

section games

variable [∀ round, Inhabited (games.Message round)] [∀ round, Inhabited (games.Challenge round)]

/-- The honest signer: the prover against the random oracle. -/
@[expose] def fsRealSigner (P : games.FSProver SK) (statement : PK → Msg → games.Statement)
    (pk : PK) (sk : SK) (msg : Msg) (cache : games.fsSpec.QueryCache) :
    ProbComp (games.FSProof × games.fsSpec.QueryCache) :=
  (simulateQ games.fsSpec.romImpl (P.fsSign (statement pk msg) sk)).run cache

end games

/-- The simulated signer: a transcript from `sim`, written over the cache. -/
@[expose] def fsSimSigner (sim : games.Statement → ProbComp games.FSTranscript)
    (statement : PK → Msg → games.Statement) (pk : PK) (msg : Msg)
    (cache : games.fsSpec.QueryCache) : ProbComp (games.FSProof × games.fsSpec.QueryCache) :=
  (fun tr => (tr.1, games.fsProgram (statement pk msg) tr.1 tr.2 cache)) <$> sim (statement pk msg)

section bridge

variable [∀ round, Inhabited (games.Message round)] [∀ round, Inhabited (games.Challenge round)]
variable [∀ context message, Decidable (games.rejects context message)]

/-- Running the signing-oracle wrapper of `fsSignatureAlg` against the random oracle is running
the adversary against `fsCmaImpl` with the honest signer, the log appended to `log`. -/
theorem run_simulateQ_romImpl_runWithSigningOracle (P : games.FSProver SK)
    (keygen : ProbComp (PK × SK)) (statement : PK → Msg → games.Statement) (pk : PK) (sk : SK)
    {α : Type} (oa : OracleComp ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)) α)
    (cache : games.fsSpec.QueryCache) (log : QueryLog (Msg →ₒ games.FSProof)) (b : Bool) :
    (fun z => (z.1.1, ((z.2, log ++ z.1.2), b))) <$> (simulateQ games.fsSpec.romImpl
        ((fsSignatureAlg P keygen statement).runWithSigningOracle pk sk oa)).run cache =
      (simulateQ (fsCmaImpl (fsRealSigner P statement pk sk)) oa).run
        ((cache, log), b) := by
  induction oa using OracleComp.inductionOn generalizing cache log with
  | pure x => simp [SignatureAlg.runWithSigningOracle]
  | query_bind t k ih =>
    rw [SignatureAlg.runWithSigningOracle, simulateQ_bind, simulateQ_spec_query, simulateQ_bind,
      simulateQ_spec_query, StateT.run_bind]
    rcases t with t | msg
    · simp only [QueryImpl.add_apply_inl, WriterT.run_bind', SignatureAlg.signingOracle,
        QueryImpl.passthrough_add, QueryImpl.liftTarget_apply, QueryImpl.id'_apply,
        WriterT.run_monadLift', simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
        bind_map_left, map_bind, fsCmaImpl, fsCmaOracleImpl, StateT.run_mk, simulateQ_spec_query,
        Functor.map_map]
      refine bind_congr fun a => ?_
      have h := ih a.1 a.2 log
      simp only [fsCmaImpl, fsCmaOracleImpl, SignatureAlg.runWithSigningOracle,
        SignatureAlg.signingOracle, QueryImpl.passthrough_add] at h
      rw [← h]
      congr 1
    · simp only [QueryImpl.add_apply_inr, WriterT.run_bind', SignatureAlg.signingOracle,
        QueryImpl.passthrough_add, QueryImpl.withLogging_apply, simulateQ_bind, simulateQ_map,
        StateT.run_bind, StateT.run_map, bind_map_left, map_bind, fsCmaImpl, fsCmaSignImpl,
        StateT.run_mk, Functor.map_map, fsRealSigner, fsSignatureAlg]
      have hlift : ∀ {β : Type} (x : OracleComp (unifSpec + games.fsSpec) β),
          (liftM x : WriterT (QueryLog (Msg →ₒ games.FSProof))
            (OracleComp (unifSpec + games.fsSpec)) β).run = (·, ∅) <$> x := fun _ => rfl
      have htell : ∀ w : QueryLog (Msg →ₒ games.FSProof),
          (tell w : WriterT (QueryLog (Msg →ₒ games.FSProof))
            (OracleComp (unifSpec + games.fsSpec)) Unit).run = pure ((), w) := fun _ => rfl
      simp only [hlift, htell, WriterT.run_pure', simulateQ_map, simulateQ_pure, StateT.run_map,
        StateT.run_pure, bind_map_left, map_pure, pure_bind, bind_assoc]
      refine bind_congr fun a => ?_
      have h := ih a.1 a.2 (log ++ [⟨msg, a.1⟩])
      simp only [fsCmaImpl, fsCmaSignImpl, fsRealSigner, SignatureAlg.runWithSigningOracle,
        SignatureAlg.signingOracle, QueryImpl.passthrough_add, fsSignatureAlg] at h
      rw [← h]
      congr 1
      funext z
      simp [List.append_assoc]

/-- The chosen-message advantage against the scheme, in the random oracle model, is the
probability that `fsCmaExperiment` with the honest signer returns `true`. -/
theorem unforgeableAdvantage_fsSignatureAlg (P : games.FSProver SK)
    (keygen : ProbComp (PK × SK)) (statement : PK → Msg → games.Statement)
    (adv : SignatureAlg.UnforgeableAdversary (fsSignatureAlg P keygen statement)) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom games.fsSpec) adv =
      𝒟[fsCmaExperiment keygen statement (fsRealSigner P statement) adv.main] {true} := by
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.rom_evalDist]
  congr 2
  simp only [SignatureAlg.unforgeableExperiment, fsCmaExperiment, simulateQ_bind,
    StateT.run'_eq, StateT.run_bind, map_bind]
  simp only [fsSignatureAlg, simulateQ_romImpl_liftM_run, bind_map_left]
  refine bind_congr fun keys => ?_
  rw [← run_simulateQ_romImpl_runWithSigningOracle P keygen statement keys.1 keys.2 _ ∅ [] false,
    bind_map_left]
  refine bind_congr fun z => ?_
  simp

end bridge

/-! ## Programming the random oracle in the signing oracle -/

/-- Writing the first `stage` rounds of a transcript adds at most `stage` entries to the
cache. -/
theorem enncard_fsProgramUpTo_le (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round)
    (cache : games.fsSpec.QueryCache) :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      (games.fsProgramUpTo input messages challenges cache stage h).enncard ≤
        cache.enncard + stage
  | 0, _ => by simp [fsProgramUpTo]
  | stage + 1, h => by
    rw [fsProgramUpTo]
    refine (QueryCache.enncard_cacheQuery_le _ _ _).trans ?_
    calc _ ≤ cache.enncard + stage + 1 := by
          gcongr
          exact enncard_fsProgramUpTo_le input messages challenges cache stage (by omega)
      _ = _ := by push_cast; ring

/-- `oa` makes at most `qS` signing queries and at most `qH` random-oracle queries on every
execution path. Uniform-sampling queries are not counted. -/
@[expose] def fsCmaQueryBound {α : Type}
    (oa : OracleComp ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)) α)
    (qS qH : ℕ) : Prop :=
  oa.IsQueryBoundP (· matches .inr _) qS ∧ oa.IsQueryBoundP (· matches .inl (.inr _)) qH

section hop

variable [∀ round, Inhabited (games.Message round)] [∀ round, Inhabited (games.Challenge round)]

open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational in
/-- **Simulating the signing oracle.** Against an adversary making at most `qS` signing and
`qH` random-oracle queries, answering signing queries with the simulator `sim`, whose
transcript is written over the cache, instead of the prover changes the run of the
chosen-message game by at most `qS * ζ + (qS * qH + C(qS, 2) * rounds) * (rounds * β)`. Here `ζ`
bounds the distance of `sim` from the prover's transcript against fresh challenges, and `β`
the probability that the query of a round of that transcript is a given point. -/
theorem measureETVDist_run_fsCmaImpl_le (P : games.FSProver SK)
    (statement : PK → Msg → games.Statement)
    (sim : games.Statement → ProbComp games.FSTranscript) {ζ β : ℝ≥0∞} (pk : PK) (sk : SK)
    (hsim : ∀ msg, letI : MeasurableSpace games.FSTranscript := ⊤;
      measureETVDist (P.honestTranscript (statement pk msg) sk) (sim (statement pk msg)) ≤ ζ)
    (hpoint : ∀ msg (round : Fin rounds) (query : games.FSQuery),
      Pr{let tr ← P.honestTranscript (statement pk msg) sk}[
        games.fsPoint (statement pk msg) tr.1.messages tr.2 round = query] ≤ β)
    {α : Type} (oa : OracleComp ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)) α)
    {qS qH : ℕ} (hQ : fsCmaQueryBound oa qS qH) :
    letI : MeasurableSpace (α × FSCmaState games Msg × Bool) := ⊤;
    measureETVDist ((simulateQ (fsCmaImpl (fsRealSigner P statement pk sk)) oa).run
        ((∅, []), false))
      ((simulateQ (fsCmaImpl (fsSimSigner sim statement pk)) oa).run ((∅, []), false)) ≤
      qS * ζ + (qS * qH + qS.choose 2 * rounds) * (rounds * β) := by
  let : MeasurableSpace (α × FSCmaState games Msg × Bool) := ⊤
  set implSim := fsCmaImpl (games := games) (fsSimSigner sim statement pk)
  set implReal := fsCmaImpl (games := games) (fsRealSigner P statement pk sk)
  let R : FSCmaState games Msg → ℝ≥0∞ := fun s => s.1.enncard
  have h_charged_tv : ∀ (t : ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)).Domain),
      (· matches .inr _) t → ∀ s : FSCmaState games Msg,
      letI : MeasurableSpace (((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)).Range t ×
        FSCmaState games Msg × Bool) := ⊤
      measureETVDist ((implSim t).run (s, false)) ((implReal t).run (s, false)) ≤
        ζ + R s * (rounds * β) := by
    rintro ((n | q) | msg) hmsg s
    · simp at hmsg
    · simp at hmsg
    · let : MeasurableSpace (((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)).Range
          (.inr msg) × FSCmaState games Msg × Bool) := ⊤
      let : MeasurableSpace (games.FSProof × games.fsSpec.QueryCache) := ⊤
      have hstep := P.measureETVDist_fsSign_le (statement pk msg) sk (sim (statement pk msg))
        (hsim msg) (hpoint msg) s.1
      simp only [implSim, implReal, fsCmaImpl, fsCmaSignImpl, QueryImpl.add_apply_inr,
        StateT.run_mk]
      rw [measureETVDist_comm]
      refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans ?_
      refine hstep.trans_eq ?_
      simp only [R]
      ring
  have h_uncharged : ∀ (t : ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)).Domain),
      ¬ (· matches .inr _) t → ∀ s : FSCmaState games Msg,
      (implSim t).run (s, false) = (implReal t).run (s, false) := by
    rintro (t | msg) ht s
    · rfl
    · simp at ht
  have h_flag : ∀ (signer : Msg → games.fsSpec.QueryCache →
      ProbComp (games.FSProof × games.fsSpec.QueryCache))
      (t : ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)).Domain)
      (p : FSCmaState games Msg × Bool),
      ∀ z ∈ support ((fsCmaImpl (games := games) signer t).run p), z.2.2 = p.2 := by
    rintro signer (t | msg) ⟨s, b⟩ z hz
    · simp only [fsCmaImpl, fsCmaOracleImpl, QueryImpl.add_apply_inl, StateT.run_mk,
        support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      rfl
    · simp only [fsCmaImpl, fsCmaSignImpl, QueryImpl.add_apply_inr, StateT.run_mk,
        support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      rfl
  have h_mono : ∀ (t : ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)).Domain)
      (p : FSCmaState games Msg × Bool), p.2 = true →
      ∀ z ∈ support ((implSim t).run p), z.2.2 = true := fun t p hp z hz =>
    (h_flag _ t p z hz).trans hp
  have h_charged : ∀ (t : ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)).Domain)
      (p : FSCmaState games Msg × Bool), p.2 = false → (· matches .inr _) t →
      (wp ((implSim t).run p) fun z => R z.2.1) ≤ R p.1 + rounds := by
    rintro ((n | q) | msg) ⟨⟨c, l⟩, b⟩ - hmsg
    · simp at hmsg
    · simp at hmsg
    · refine wp_le_const_of_support _ fun z hz => ?_
      simp only [implSim, fsCmaImpl, fsCmaSignImpl, fsSimSigner, QueryImpl.add_apply_inr,
        StateT.run_mk, support_map] at hz
      obtain ⟨_, ⟨tr, -, rfl⟩, rfl⟩ := hz
      exact enncard_fsProgramUpTo_le _ _ _ c rounds le_rfl
  have h_growth : ∀ (t : ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)).Domain)
      (p : FSCmaState games Msg × Bool), p.2 = false →
      ¬ (· matches .inr _) t → (· matches .inl (.inr _)) t →
      ∀ z ∈ support ((implSim t).run p), R z.2.1 ≤ R p.1 + 1 := by
    rintro ((n | q) | msg) ⟨⟨c, l⟩, b⟩ - hnc hg z hz
    · simp at hg
    · simp only [implSim, fsCmaImpl, fsCmaOracleImpl, QueryImpl.add_apply_inl, StateT.run_mk,
        support_map, OracleSpec.romImpl_apply_inr, randomOracle.run_eq] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      simp only [R]
      rcases hq : c q with _ | v
      · rw [hq] at hy
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
        obtain ⟨u, -, rfl⟩ := hy
        exact QueryCache.enncard_cacheQuery_le c q u
      · rw [hq] at hy
        rw [(by simpa using hy : y = (v, c))]
        exact le_self_add
    · simp at hnc
  have h_free : ∀ (t : ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)).Domain)
      (p : FSCmaState games Msg × Bool), p.2 = false →
      ¬ (· matches .inr _) t → ¬ (· matches .inl (.inr _)) t →
      ∀ z ∈ support ((implSim t).run p), R z.2.1 ≤ R p.1 := by
    rintro ((n | q) | msg) ⟨⟨c, l⟩, b⟩ - hnc hng z hz
    · simp only [implSim, fsCmaImpl, fsCmaOracleImpl, QueryImpl.add_apply_inl, StateT.run_mk,
        support_map, OracleSpec.romImpl, unifFwdImpl, QueryImpl.liftTarget_apply_run] at hz
      obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := hz
      exact le_rfl
    · simp at hng
    · simp at hnc
  have h_bridge := measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad
    implSim implReal (· matches .inr _) (fun s => ζ + R s * (rounds * β))
    h_charged_tv h_uncharged h_mono oa hQ.1 ((∅, []), false)
  have h_bad : Pr{let z ← (simulateQ implSim oa).run ((∅, []), false)}[z.2.2 = true] = 0 := by
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hbad => ?_
    have hinv := OracleComp.simulateQ_run_preserves_inv_of_query implSim
      (fun s : FSCmaState games Msg × Bool => s.2 = false)
      (fun t s hs y hy => (h_flag _ t s y hy).trans hs) oa ((∅, []), false) rfl z hz
    simp [hinv] at hbad
  have h_slack := expectedQuerySlack_expected_resource_le implSim (· matches .inr _)
    (· matches .inl (.inr _)) R ζ (rounds * β) rounds h_charged h_growth h_free oa hQ.1 hQ.2
    ((∅, []) : FSCmaState games Msg)
  have hR0 : R ((∅, []) : FSCmaState games Msg) = 0 := QueryCache.enncard_empty
  rw [measureETVDist_comm]
  refine h_bridge.trans ?_
  rw [h_bad, add_zero]
  refine h_slack.trans_eq ?_
  rw [hR0, mul_zero, zero_add]

variable [∀ context message, Decidable (games.rejects context message)] in
/-- **Simulating the signing oracle**, on the chosen-message experiment: the honest signer wins
with probability at most that of the simulated signer, plus
`qS * ζ + (qS * qH + C(qS, 2) * rounds) * (rounds * β)`, when `sim` and `β` satisfy
`measureETVDist_run_fsCmaImpl_le`'s hypotheses on every generated key. -/
theorem evalDist_fsCmaExperiment_le_sim (P : games.FSProver SK) (keygen : ProbComp (PK × SK))
    (statement : PK → Msg → games.Statement)
    (sim : games.Statement → ProbComp games.FSTranscript) {ζ β : ℝ≥0∞}
    (hsim : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg,
      letI : MeasurableSpace games.FSTranscript := ⊤;
      measureETVDist (P.honestTranscript (statement pk msg) sk) (sim (statement pk msg)) ≤ ζ)
    (hpoint : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg (round : Fin rounds)
      (query : games.FSQuery),
      Pr{let tr ← P.honestTranscript (statement pk msg) sk}[
        games.fsPoint (statement pk msg) tr.1.messages tr.2 round = query] ≤ β)
    (main : PK → OracleComp ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof))
      (Msg × games.FSProof))
    {qS qH : ℕ} (hQ : ∀ pk, fsCmaQueryBound (main pk) qS qH) :
    𝒟[fsCmaExperiment keygen statement (fsRealSigner P statement) main] {true} ≤
      𝒟[fsCmaExperiment keygen statement (fun pk _ => fsSimSigner sim statement pk) main]
          {true} +
        (qS * ζ + (qS * qH + qS.choose 2 * rounds) * (rounds * β)) := by
  set slack : ℝ≥0∞ := qS * ζ + (qS * qH + qS.choose 2 * rounds) * (rounds * β)
  have h_tv : measureETVDist (fsCmaExperiment keygen statement (fsRealSigner P statement) main)
      (fsCmaExperiment keygen statement (fun pk _ => fsSimSigner sim statement pk) main) ≤
        slack := by
    refine (measureETVDist_bind_left_le_tsum keygen _ _).trans ?_
    calc _ ≤ ∑' x : PK × SK, Pr{let y ← keygen}[y = x] * slack := by
          refine tsum_le_tsum fun ⟨pk, sk⟩ => ?_
          by_cases hx : (pk, sk) ∈ support keygen
          · gcongr
            let : MeasurableSpace ((Msg × games.FSProof) × FSCmaState games Msg × Bool) := ⊤
            exact (OracleComp.measureETVDist_bind_right_le _ _ _).trans
              (measureETVDist_run_fsCmaImpl_le P statement sim pk sk (hsim pk sk hx)
                (hpoint pk sk hx) (main pk) (hQ pk))
          · rw [prEvent_eq_zero_of_not_mem_support _ hx]
            simp
      _ = slack := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
  have h := prEvent_le_prEvent_add_measureETVDist
    (fsCmaExperiment keygen statement (fsRealSigner P statement) main)
    (fsCmaExperiment keygen statement (fun pk _ => fsSimSigner sim statement pk) main)
    (· = true) Measurable.of_discrete
  rw [prEvent_eq_evalDist _ _ Measurable.of_discrete,
    prEvent_eq_evalDist _ _ Measurable.of_discrete] at h
  simp only [Set.ofPred_eq_eq_singleton] at h
  exact h.trans (add_le_add le_rfl h_tv)

end hop


/-! ## Statements of random-oracle queries -/

/-- The statement of a random-oracle query: the statement of its context. -/
@[expose] def fsQueryStatement (query : games.FSQuery) : games.Statement :=
  games.statement query.1.castSucc query.2.1

omit [DecidableEq games.FSQuery] in
/-- The contexts of a transcript carry its statement. -/
theorem statement_fsContext (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round) :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      games.statement ⟨stage, by omega⟩ (games.fsContext input messages challenges stage h) =
        input
  | 0, _ => games.statement_initial input
  | stage + 1, h => (games.statement_extend ⟨stage, by omega⟩ _ _ _).trans
      (statement_fsContext input messages challenges stage (by omega))

omit [DecidableEq games.FSQuery] in
/-- The query of a round of a transcript carries the transcript's statement. -/
theorem fsQueryStatement_fsPoint (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round) (round : Fin rounds) :
    games.fsQueryStatement (games.fsPoint input messages challenges round) = input :=
  statement_fsContext input messages challenges round.val round.isLt.le

open scoped Classical in
omit [DecidableEq games.FSQuery] in
/-- The verifier's walk queries the random oracle only at queries carrying its statement, and
its contexts carry that statement. -/
theorem fsTrace_queries (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round) :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      IsQueryBoundP (games.fsTrace input messages stage h)
          (fun t => ¬ Sum.elim (fun _ => True) (fun query => games.fsQueryStatement query = input)
            t) 0 ∧
        ∀ z ∈ support (games.fsTrace input messages stage h),
          games.statement ⟨stage, by omega⟩ z.1 = input
  | 0, _ => by
    refine ⟨by simp [fsTrace], fun z hz => ?_⟩
    simp only [fsTrace, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact games.statement_initial input
  | stage + 1, h => by
    obtain ⟨hq, hs⟩ := fsTrace_queries input messages stage (by omega)
    constructor
    · simp only [fsTrace]
      refine isQueryBoundP_bind (n := 0) (m := 0) hq fun y hy => ?_
      refine isQueryBoundP_bind (n := 0) (m := 0) ?_ fun _ _ => by simp
      refine (isQueryBoundP_query_iff _ (Sum.inr _) 0).2 fun hbad => ?_
      exact absurd (hs y hy) hbad
    · intro z hz
      simp only [fsTrace, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨y, hy, x, -, rfl⟩ := hz
      exact (games.statement_extend ⟨stage, by omega⟩ _ _ _).trans (hs y hy)

variable [∀ context message, Decidable (games.rejects context message)] in
/-- **The verifier reads only its statement's queries.** Two caches that agree at every query
carrying the statement give the verifier the same verdicts and candidate witnesses. -/
theorem fst_map_run_fsVerifyTrace_eq
    (input : games.Statement) (proof : games.FSProof)
    {cache cache' : games.fsSpec.QueryCache}
    (hcache : ∀ query, games.fsQueryStatement query = input → cache query = cache' query) :
    Prod.fst <$> (simulateQ games.fsSpec.romImpl (games.fsVerifyTrace input proof)).run cache =
      Prod.fst <$> (simulateQ games.fsSpec.romImpl (games.fsVerifyTrace input proof)).run
        cache' := by
  refine OracleSpec.fst_map_run_simulateQ_romImpl_eq_of_allQueriesSatisfy ?_ hcache
  classical
  rw [← isQueryBoundP_zero_iff]
  simp only [fsVerifyTrace]
  exact isQueryBoundP_bind (n := 0) (m := 0)
    (games.fsTrace_queries input proof.messages rounds le_rfl).1 fun _ _ => by simp

/-! ## The forger without a signing oracle -/

/-- Running a stateful simulation and then the outer handler `impl` is one simulation on the pair
of states, whose handler runs each query's inner answer under `impl`. -/
theorem run_simulateQ_run_simulateQ {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {σ τ α : Type} (inner : QueryImpl spec (StateT σ (OracleComp spec')))
    (outer : QueryImpl spec' (StateT τ ProbComp)) (oa : OracleComp spec α) (s : σ) (c : τ) :
    (simulateQ outer ((simulateQ inner oa).run s)).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (⟨fun t => StateT.mk fun p => (fun z => (z.1.1, (z.1.2, z.2))) <$>
          (simulateQ outer ((inner t).run p.1)).run p.2⟩ :
            QueryImpl spec (StateT (σ × τ) ProbComp)) oa).run (s, c) := by
  induction oa using OracleComp.inductionOn generalizing s c with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_mk, map_bind,
      bind_map_left]
    exact bind_congr fun z => ih z.1.1 z.1.2 z.2

/-- Writing an entry into the first cache of a left-biased union writes it into the union. -/
theorem union_cacheQuery (first second : games.fsSpec.QueryCache) (query : games.FSQuery)
    (challenge : games.fsSpec.Range query) :
    (first.cacheQuery query challenge).union second =
      (first.union second).cacheQuery query challenge := by
  ext1 query'
  by_cases h : query' = query
  · subst h
    simp
  · simp [QueryCache.cacheQuery_of_ne _ _ h]

/-- Writing an entry that the first cache lacks into the second cache of a left-biased union
writes it into the union. -/
theorem union_cacheQuery_of_eq_none (first second : games.fsSpec.QueryCache)
    (query : games.FSQuery) (challenge : games.fsSpec.Range query) (h : first query = none) :
    first.union (second.cacheQuery query challenge) =
      (first.union second).cacheQuery query challenge := by
  ext1 query'
  by_cases h' : query' = query
  · subst h'
    simp [h]
  · simp [QueryCache.cacheQuery_of_ne _ _ h']

/-- Programming a transcript into the first cache of a left-biased union programs the union. -/
theorem union_fsProgramUpTo (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round)
    (first second : games.fsSpec.QueryCache) :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      (games.fsProgramUpTo input messages challenges first stage h).union second =
        games.fsProgramUpTo input messages challenges (first.union second) stage h
  | 0, _ => rfl
  | stage + 1, h => by
    rw [fsProgramUpTo, fsProgramUpTo, union_cacheQuery,
      union_fsProgramUpTo input messages challenges first second stage (by omega)]

/-- An entry of a programmed cache is an entry of the original cache or a query carrying the
transcript's statement. -/
theorem isSome_fsProgramUpTo (input : games.Statement)
    (messages : (round : Fin rounds) → games.Message round)
    (challenges : (round : Fin rounds) → games.Challenge round)
    (cache : games.fsSpec.QueryCache) (query : games.FSQuery) :
    ∀ (stage : ℕ) (h : stage ≤ rounds),
      (games.fsProgramUpTo input messages challenges cache stage h query).isSome →
        (cache query).isSome ∨ games.fsQueryStatement query = input
  | 0, _, hq => Or.inl hq
  | stage + 1, h, hq => by
    rw [fsProgramUpTo] at hq
    by_cases hp : query = games.fsPoint input messages challenges ⟨stage, by omega⟩
    · exact Or.inr (hp ▸ fsQueryStatement_fsPoint input messages challenges _)
    · rw [QueryCache.cacheQuery_of_ne _ _ hp] at hq
      exact isSome_fsProgramUpTo input messages challenges cache query stage (by omega) hq

/-- The oracles of the no-message forger built from a chosen-message adversary: hash queries
answered from a private table of programmed points when it holds them and forwarded to the
random oracle otherwise; signing queries answered by a transcript from `sim`, written into the
table and logged. -/
@[expose, simps] def fsNmaImpl (sim : games.Statement → ProbComp games.FSTranscript)
    (statement : PK → Msg → games.Statement) (pk : PK) :
    QueryImpl ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof))
      (StateT (FSCmaState games Msg) (OracleComp (unifSpec + games.fsSpec))) :=
  ⟨fun t => match t with
    | .inl (.inl n) => StateT.mk fun s =>
        (·, s) <$> query (spec := unifSpec + games.fsSpec) (.inl n)
    | .inl (.inr q) => StateT.mk fun s => match s.1 q with
        | some u => pure (u, s)
        | none => (·, s) <$> query (spec := unifSpec + games.fsSpec) (.inr q)
    | .inr msg => StateT.mk fun s =>
        (fun tr => (tr.1, (games.fsProgram (statement pk msg) tr.1 tr.2 s.1,
          s.2 ++ [⟨msg, tr.1⟩]))) <$> liftM (sim (statement pk msg))⟩

/-- **The no-message forger.** It runs the chosen-message adversary `main` against
`fsNmaImpl`, and outputs its forged message and proof. -/
@[expose] def fsNmaForger (sim : games.Statement → ProbComp games.FSTranscript)
    (statement : PK → Msg → games.Statement)
    (main : PK → OracleComp ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof))
      (Msg × games.FSProof)) (pk : PK) :
    OracleComp (unifSpec + games.fsSpec) (Msg × games.FSProof) :=
  Prod.fst <$> (simulateQ (fsNmaImpl sim statement pk) (main pk)).run (∅, [])

/-- `fsNmaImpl` run against the random oracle, as one handler on the table, the log and the
random oracle's cache. -/
@[expose] def fsNmaRomImpl (sim : games.Statement → ProbComp games.FSTranscript)
    (statement : PK → Msg → games.Statement) (pk : PK) :
    QueryImpl ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof))
      (StateT (FSCmaState games Msg × games.fsSpec.QueryCache) ProbComp) :=
  ⟨fun t => StateT.mk fun p => (fun z => (z.1.1, (z.1.2, z.2))) <$>
    (simulateQ games.fsSpec.romImpl ((fsNmaImpl sim statement pk t).run p.1)).run p.2⟩

/-- Seen through the left-biased union of its table and the random oracle's cache,
`fsNmaRomImpl` is the chosen-message game with the simulated signer. -/
theorem map_run_fsNmaRomImpl (sim : games.Statement → ProbComp games.FSTranscript)
    (statement : PK → Msg → games.Statement) (pk : PK)
    (t : ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)).Domain)
    (p : FSCmaState games Msg × games.fsSpec.QueryCache) :
    Prod.map id (fun p : FSCmaState games Msg × games.fsSpec.QueryCache =>
        (((p.1.1.union p.2, p.1.2) : FSCmaState games Msg), false)) <$>
        (fsNmaRomImpl sim statement pk t).run p =
      (fsCmaImpl (fsSimSigner sim statement pk) t).run ((p.1.1.union p.2, p.1.2), false) := by
  rcases p with ⟨⟨table, log⟩, cache⟩
  rcases t with ((n | q) | msg)
  · simp [fsNmaRomImpl, fsNmaImpl, fsCmaImpl, fsCmaOracleImpl, OracleSpec.romImpl, unifFwdImpl]
  · rcases ht : table q with _ | u
    · rcases hc : cache q with _ | v
      · simp only [add_apply_inl, add_apply_inr, fsNmaRomImpl, fsNmaImpl,
            HasQuery.instOfMonadLift_query, QueryImpl.mk_apply, StateT.run_mk, ht, simulateQ_map,
            simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            QueryImpl.add_apply_inr, QueryImpl.withCaching_apply, uniformSampleImpl_apply, map_bind,
            id_map, StateT.run_bind, StateT.run_get, StateT.run_map, pure_bind, hc,
            StateT.run_monadLift, monadLift_self, bind_pure_comp, StateT.run_modifyGet,
            Functor.map_map, Prod.map_apply, id_eq, fsCmaImpl, fsCmaOracleImpl,
            QueryImpl.add_apply_inl, QueryCache.union_apply, Option.or_self]
        refine congrArg (· <$> _) (funext fun challenge => ?_)
        simp only [union_cacheQuery_of_eq_none table cache q challenge ht]
      · simp [fsNmaRomImpl, fsNmaImpl, fsCmaImpl, fsCmaOracleImpl, ht, hc]
    · simp [fsNmaRomImpl, fsNmaImpl, fsCmaImpl, fsCmaOracleImpl, ht]
  · simp [fsNmaRomImpl, fsNmaImpl, fsCmaImpl, fsCmaSignImpl, fsSimSigner,
      OracleSpec.simulateQ_romImpl_liftM_run, union_fsProgramUpTo, fsProgram]

/-- `fsNmaForger`'s adversary run against the random oracle is the run of `fsNmaRomImpl`. -/
theorem run_simulateQ_romImpl_fsNmaImpl (sim : games.Statement → ProbComp games.FSTranscript)
    (statement : PK → Msg → games.Statement) (pk : PK) {α : Type}
    (oa : OracleComp ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)) α)
    (s : FSCmaState games Msg) (cache : games.fsSpec.QueryCache) :
    (simulateQ games.fsSpec.romImpl ((simulateQ (fsNmaImpl sim statement pk) oa).run s)).run
        cache =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (fsNmaRomImpl sim statement pk) oa).run (s, cache) :=
  run_simulateQ_run_simulateQ _ _ oa s cache

open scoped Classical in
/-- Every programmed point of `fsNmaRomImpl`'s table carries the statement of a logged
message. -/
theorem fsNmaRomImpl_table_invariant (sim : games.Statement → ProbComp games.FSTranscript)
    (statement : PK → Msg → games.Statement) (pk : PK) {α : Type}
    (oa : OracleComp ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof)) α)
    (w) (hw : w ∈ support ((simulateQ (fsNmaRomImpl sim statement pk) oa).run ((∅, []), ∅)))
    (query : games.FSQuery) (hq : (w.2.1.1 query).isSome) :
    ∃ msg, w.2.1.2.wasQueried msg = true ∧ games.fsQueryStatement query = statement pk msg := by
  refine OracleComp.simulateQ_run_preserves_inv_of_query (fsNmaRomImpl sim statement pk)
    (fun p : FSCmaState games Msg × games.fsSpec.QueryCache => ∀ query,
      (p.1.1 query).isSome →
        ∃ msg, p.1.2.wasQueried msg = true ∧ games.fsQueryStatement query = statement pk msg)
    ?_ oa ((∅, []), ∅) (by simp) w hw query hq
  rintro ((n | q) | msg) ⟨⟨table, log⟩, cache⟩ hinv y hy
  · simp only [add_apply_inl, fsNmaRomImpl, romImpl, unifFwdImpl, QueryImpl.ofLift_eq_id',
        fsNmaImpl, HasQuery.instOfMonadLift_query, add_apply_inr, QueryImpl.mk_apply, StateT.run_mk,
        simulateQ_map, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.id'_apply, id_map,
        StateT.run_map, StateT.run_monadLift, monadLift_self, bind_pure_comp, Functor.map_map,
        Prod.mk.eta, MonadAttach.support_map, support_liftM, Set.range_id, Set.image_univ,
        Set.mem_range] at hy
    obtain ⟨_, rfl⟩ := hy
    exact hinv
  · rcases ht : table q with _ | u
    · simp only [fsNmaRomImpl, fsNmaImpl, ht, StateT.run_mk, simulateQ_map, StateT.run_map,
        Functor.map_map, support_map, Set.mem_image] at hy
      obtain ⟨_, -, rfl⟩ := hy
      exact hinv
    · simp only [add_apply_inl, add_apply_inr, fsNmaRomImpl, fsNmaImpl,
          HasQuery.instOfMonadLift_query, QueryImpl.mk_apply, StateT.run_mk, ht, simulateQ_pure,
          StateT.run_pure, map_pure, MonadAttach.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact hinv
  · simp only [add_apply_inr, fsNmaRomImpl, fsNmaImpl, add_apply_inl,
        HasQuery.instOfMonadLift_query, QueryImpl.mk_apply, StateT.run_mk, simulateQ_map,
        StateT.run_map, simulateQ_romImpl_liftM_run, Functor.map_map, MonadAttach.support_map,
        Set.mem_image, MonadAttach.mem_support, Prod.exists] at hy
    obtain ⟨proof, challenges, -, rfl⟩ := hy
    intro query hq
    rcases isSome_fsProgramUpTo _ _ _ table query rounds le_rfl hq with hold | hnew
    · obtain ⟨m, hm, hs⟩ := hinv query hold
      exact ⟨m, by simp [QueryLog.wasQueried_append, hm], hs⟩
    · exact ⟨msg, by simp [QueryLog.wasQueried_append, QueryLog.wasQueried_cons_self], hnew⟩

variable [∀ context message, Decidable (games.rejects context message)]

open scoped Classical in
/-- **The simulated game is won by the no-message forger.** With signing queries answered by
`sim`, a forgery on a message never signed, verified against the programmed oracle, is a proof
that `fsNmaForger` makes verify against the random oracle, when the statement map is injective in
the message. -/
theorem prEvent_fsCmaSim_le_fsExtractionRun
    (sim : games.Statement → ProbComp games.FSTranscript)
    (statement : PK → Msg → games.Statement)
    (main : PK → OracleComp ((unifSpec + games.fsSpec) + (Msg →ₒ games.FSProof))
      (Msg × games.FSProof)) (pk : PK) (hinj : Function.Injective (statement pk)) :
    Pr{let b ← (do
        let z ← (simulateQ (fsCmaImpl (fsSimSigner sim statement pk)) (main pk)).run
          ((∅, []), false)
        let verified ← (simulateQ games.fsSpec.romImpl
          (games.fsVerify (statement pk z.1.1) z.1.2)).run' z.2.1.1
        return (!z.2.1.2.wasQueried z.1.1 && verified))}[b = true] ≤
      Pr{let z ← (games.fsExtractionRun
        ((fun out => (statement pk out.1, out.2)) <$> fsNmaForger sim statement main pk))}[
          z.1.2.1 = true] := by
  let proj : FSCmaState games Msg × games.fsSpec.QueryCache → FSCmaState games Msg × Bool :=
    fun p => ((p.1.1.union p.2, p.1.2), false)
  have hA : (simulateQ (fsCmaImpl (fsSimSigner sim statement pk)) (main pk)).run
      ((∅, []), false) =
      Prod.map id proj <$> (simulateQ (fsNmaRomImpl sim statement pk) (main pk)).run
        ((∅, []), ∅) := by
    rw [OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ proj
      (map_run_fsNmaRomImpl sim statement pk)]
    congr 2
  have hB : games.fsExtractionRun
      ((fun out => (statement pk out.1, out.2)) <$> fsNmaForger sim statement main pk) =
      (simulateQ (fsNmaRomImpl sim statement pk) (main pk)).run ((∅, []), ∅) >>= fun w =>
        (fun z => ((statement pk w.1.1, z.1), z.2)) <$> (simulateQ games.fsSpec.romImpl
          (games.fsVerifyTrace (statement pk w.1.1) w.1.2)).run w.2.2 := by
    simp only [fsExtractionRun, fsNmaForger, Functor.map_map, simulateQ_bind, StateT.run_bind,
      run_simulateQ_romImpl_fsNmaImpl, bind_map_left]
    refine bind_congr fun w => ?_
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun z => ?_
    simp
  rw [hA, hB, bind_map_left]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun w hw => ?_
  rcases hq : w.2.1.2.wasQueried w.1.1
  · have hcache : ∀ query, games.fsQueryStatement query = statement pk w.1.1 →
        (w.2.1.1.union w.2.2) query = w.2.2 query := by
      intro query hquery
      rcases htab : w.2.1.1 query with _ | u
      · simp [htab]
      · obtain ⟨m, hm, hs⟩ := fsNmaRomImpl_table_invariant sim statement pk (main pk) w hw query
          (by simp [htab])
        rw [hinj (hquery.symm.trans hs)] at hq
        simp [hm] at hq
    have heq := fst_map_run_fsVerifyTrace_eq (statement pk w.1.1) w.1.2 hcache
    have hL : (do
        let verified ← (simulateQ games.fsSpec.romImpl
          (games.fsVerify (statement pk w.1.1) w.1.2)).run' (w.2.1.1.union w.2.2)
        return (!false && verified)) =
        (fun x => x.1) <$> (Prod.fst <$> (simulateQ games.fsSpec.romImpl
          (games.fsVerifyTrace (statement pk w.1.1) w.1.2)).run (w.2.1.1.union w.2.2)) := by
      simp [fsVerify, StateT.run'_eq, map_eq_bind_pure_comp]
    simp only [Prod.map_fst, id_eq, Prod.map_snd, proj, hq]
    rw [hL, heq, prEvent_map, prEvent_map, prEvent_map]
  · simp [hq, proj]

/-- **EUF-CMA of multi-round Fiat–Shamir signatures in the random oracle model.** Let `sim`
simulate the prover's transcript on every generated key within `ζ`, let the query of each round
of the prover's transcript be a given point with probability at most `β`, and let the statement
map be injective in the message. Then an adversary making at most `qS` signing and `qH`
random-oracle queries wins the chosen-message game with probability at most that of the
no-message forger `fsNmaForger` making the verifier accept on the statement of its message, plus
`qS * ζ + (qS * qH + C(qS, 2) * rounds) * (rounds * β)`. -/
theorem unforgeableAdvantage_fsSignatureAlg_le [∀ round, Inhabited (games.Message round)]
    [∀ round, Inhabited (games.Challenge round)] (P : games.FSProver SK)
    (keygen : ProbComp (PK × SK)) (statement : PK → Msg → games.Statement)
    (sim : games.Statement → ProbComp games.FSTranscript) {ζ β : ℝ≥0∞}
    (hinj : ∀ pk sk, (pk, sk) ∈ support keygen → Function.Injective (statement pk))
    (hsim : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg,
      letI : MeasurableSpace games.FSTranscript := ⊤;
      measureETVDist (P.honestTranscript (statement pk msg) sk) (sim (statement pk msg)) ≤ ζ)
    (hpoint : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg (round : Fin rounds)
      (query : games.FSQuery),
      Pr{let tr ← P.honestTranscript (statement pk msg) sk}[
        games.fsPoint (statement pk msg) tr.1.messages tr.2 round = query] ≤ β)
    (adv : SignatureAlg.UnforgeableAdversary (fsSignatureAlg P keygen statement))
    {qS qH : ℕ} (hQ : ∀ pk, fsCmaQueryBound (adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom games.fsSpec) adv ≤
      𝒟[do
        let (pk, _) ← keygen
        let z ← games.fsExtractionRun
          ((fun out : Msg × games.FSProof => (statement pk out.1, out.2)) <$>
            fsNmaForger sim statement adv.main pk)
        return z.1.2.1] {true} +
        (qS * ζ + (qS * qH + qS.choose 2 * rounds) * (rounds * β)) := by
  rw [unforgeableAdvantage_fsSignatureAlg]
  refine (evalDist_fsCmaExperiment_le_sim P keygen statement sim hsim hpoint adv.main hQ).trans
    (add_le_add ?_ le_rfl)
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun ⟨pk, sk⟩ hkey => ?_
  refine (prEvent_fsCmaSim_le_fsExtractionRun sim statement adv.main pk
    (hinj pk sk hkey)).trans_eq ?_
  dsimp only
  rw [bind_pure_comp, prEvent_map]

end RoundByRound.KnowledgeExtractionFamily
