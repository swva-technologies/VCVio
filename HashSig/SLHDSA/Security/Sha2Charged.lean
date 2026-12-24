/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2GoodStep

/-!
# The deferred SHA-2 world charges its hazards to the potential

`sha2DTImpl_isChargedStep` shows that the deferred world, at the queries `Sha2Allowed ρ`, leaves
its good states with probability at most what it adds to the potential `sha2Pot`: only a fresh
digest at an inner or an `hmsg` string can leave them, by landing in a set of at most
`2 · sha2Cnt + 1` digests or, at an `hmsg` string, by beginning with the root.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}

/-! ## The values the counted roles show -/

/-- The digest a counted role shows: the answer at an `hmsg` or inner string, the inner digest of an
outer string. -/
@[expose] def sha2RoleVal (E : (sha2ExtSpec vp).QueryCache) : Sha2Role vp → Bytes (sha2Dl vp)
  | .hmsg r s rest =>
      ((E (.inl (.hmsg r s rest)) : Option (Bytes (sha2Dl vp)))).getD (Vector.replicate _ 0)
  | .inner k o msg =>
      ((E (.inl (.inner k o msg)) : Option (Bytes (sha2Dl vp)))).getD (Vector.replicate _ 0)
  | .outer _ e => e
  | _ => Vector.replicate _ 0

/-- The digest an MGF1 string would be the block of: its first digest-length bytes. -/
@[expose] def sha2RolePre : Sha2Role vp → Bytes (sha2Dl vp)
  | .hmsg _ _ rest => bytesOfList (sha2Dl vp) rest
  | _ => Vector.replicate _ 0

/-- The first `n` bytes of a uniform digest are the root with probability at most
`1 / |Bytes n|`. -/
theorem prEvent_uniformSample_take_eq_le (ρ : Bytes vp.params.n) :
    Pr{let u ← $ᵗ (Bytes (sha2Dl vp))}[u.toList.take vp.params.n = ρ.toList] ≤
      (Nat.card (Bytes vp.params.n) : ℝ≥0∞)⁻¹ := by
  by_cases hn : vp.params.n ≤ sha2Dl vp
  · refine le_of_eq (Eq.trans (prEvent_congr _ _ _ fun u => ?_)
      (prEvent_uniformSample_prefixBytes_eq hn ρ))
    rw [← toList_prefixBytes_of_le hn, Vector.toList_inj]
  · refine (prEvent_mono_of_support _ _ (fun _ => False) fun u _ hu => ?_).trans
      (by rw [prEvent_false]; exact zero_le)
    have := congrArg List.length hu
    simp only [List.length_take, Vector.length_toList] at this
    omega

/-- A charge of `0`: every outcome of the step is good, and the potential does not drop. -/
theorem sha2Charge_of_forall {β : Type} {ρ : Bytes vp.params.n} {mx : ProbComp (β × Sha2DState vp)}
    {s : Sha2DState vp} (hg : ∀ z ∈ support mx, Sha2Good vp ρ z.2)
    (hmono : ∀ z ∈ support mx, sha2Pot s.1.2 ≤ sha2Pot z.2.1.2) :
    ∃ w : ℝ≥0∞, Pr{let z ← mx}[¬Sha2Good vp ρ z.2] ≤ w ∧
      ∀ z ∈ support mx, w + sha2Pot s.1.2 ≤ sha2Pot z.2.1.2 := by
  refine ⟨0, ?_, fun z hz => by rw [zero_add]; exact hmono z hz⟩
  refine (prEvent_mono_of_support _ _ (fun _ => False) fun z hz h => h (hg z hz)).trans ?_
  rw [prEvent_false]

/-- A charge of a draw: the step draws `u` uniformly and lands on `F u`; off a set of `u` of
probability at most `w`, the outcome is good, and every outcome adds `w` to the potential. -/
theorem sha2Charge_of_draw {β T : Type} [SampleableType T] {ρ : Bytes vp.params.n}
    {s : Sha2DState vp} {mx : ProbComp (β × Sha2DState vp)} (F : T → β × Sha2DState vp)
    (hmx : mx = F <$> ($ᵗ T : ProbComp T)) (B : T → Prop) (w : ℝ≥0∞)
    (hg : ∀ u, ¬B u → Sha2Good vp ρ (F u).2) (hB : Pr{let u ← $ᵗ T}[B u] ≤ w)
    (hpot : ∀ u, w + sha2Pot s.1.2 ≤ sha2Pot (F u).2.1.2) :
    ∃ w' : ℝ≥0∞, Pr{let z ← mx}[¬Sha2Good vp ρ z.2] ≤ w' ∧
      ∀ z ∈ support mx, w' + sha2Pot s.1.2 ≤ sha2Pot z.2.1.2 := by
  subst hmx
  refine ⟨w, ?_, fun z hz => ?_⟩
  · rw [prEvent_map]
    exact (prEvent_mono_of_support _ _ B fun u _ h => by_contra fun hB' => h (hg u hB')).trans hB
  · rw [support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hpot u

/-- A query of a lazy random oracle at a point it does not hold is a fresh uniform answer. -/
theorem randomOracle_run_of_none {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t, SampleableType (spec.Range t)] {c : spec.QueryCache} {t : ι} (h : c t = none) :
    (spec.randomOracle t).run c = (fun u => (u, c.cacheQuery t u)) <$> ($ᵗ spec.Range t) := by
  rw [randomOracle.run_eq, h, map_eq_bind_pure_comp]
  rfl

/-- A query of a lazy random oracle at a point it holds is the cached answer. -/
theorem randomOracle_run_of_some {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t, SampleableType (spec.Range t)] {c : spec.QueryCache} {t : ι} {u : spec.Range t}
    (h : c t = some u) : (spec.randomOracle t).run c = pure (u, c) := by
  rw [randomOracle.run_eq, h]

/-! ## The charge at an inner string -/

/-- **The simulator's step at an inner string** is charged: a fresh digest leaves the good states
only by meeting one of at most `2 · sha2Cnt` digests. -/
theorem sha2Charge_sim_inner {ρ : Bytes vp.params.n} {st : Sha2SimState vp}
    {E : (sha2ExtSpec vp).QueryCache} {l : List (Sha2SigQuery vp)}
    (hg : Sha2Good vp ρ ((st, E), l)) (k o : Bytes vp.params.n) (msg : List Byte) :
    ∃ w : ℝ≥0∞,
      Pr{let z ← (sha2DTImpl vp (.inr (.inr (.inner k o msg)))).run ((st, E), l)}[
        ¬Sha2Good vp ρ z.2] ≤ w ∧
      ∀ z ∈ support ((sha2DTImpl vp (.inr (.inr (.inner k o msg)))).run ((st, E), l)),
        w + sha2Pot ((st, E), l).1.2 ≤ sha2Pot z.2.1.2 := by
  have hrun : (sha2DTImpl vp (.inr (.inr (.inner k o msg)))).run ((st, E), l) =
      (fun y => (y.1, ((sha2RevIUpd st k o msg y.1, y.2), l))) <$>
        ((sha2ExtSpec vp).randomOracle (.inl (.inner k o msg))).run E := by
    rw [sha2DTImpl_run, sha2TImpl_false_role,
      sha2TImpl_run_role_of_simRole id _ (sha2SimRole_inner_run k o msg st), Functor.map_map]
    simp only [sha2StepLog, List.append_nil, id]
  rw [hrun]
  cases h₀ : E (.inl (.inner k o msg)) with
  | some e =>
      have hst : sha2RevIUpd st k o msg e = st := by
        obtain ⟨om, hom⟩ := Option.isSome_iff_exists.1 (hg.inv.innerRevI k o msg e h₀)
        change st.revI (k, e) = some om at hom
        simp [sha2RevIUpd, hom]
      rw [randomOracle_run_of_some h₀, map_pure]
      refine sha2Charge_of_forall (fun z hz => ?_) (fun z hz => ?_)
      · rw [(mem_support_pure_iff _ _).1 hz]
        simpa [hst] using hg
      · rw [(mem_support_pure_iff _ _).1 hz]
  | none =>
      refine sha2Charge_of_draw (T := (sha2ExtSpec vp).Range (.inl (.inner k o msg)))
        (fun u => (u, ((sha2RevIUpd st k o msg u, E.cacheQuery (.inl (.inner k o msg)) u), l)))
        (by rw [randomOracle_run_of_none h₀, Functor.map_map])
        (fun u => (∃ o' msg', E (.inl (.inner k o' msg')) = some u) ∨
          (E (.inl (.outer k u))).isSome) (sha2InnerWeight E) (fun u hu => ?_) ?_ (fun u => ?_)
      · push Not at hu
        exact sha2Good_sim_inner_fresh hg h₀ u (fun o' msg' h => hu.1 o' msg' h)
          (by simpa using hu.2)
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
      · exact sha2Pot_cacheQuery_of_counted (j₀ := .inner k o msg) u trivial id h₀

/-! ## The charge at an `hmsg` string -/

/-- **The simulator's step at an `hmsg` string it neither holds nor routes** is charged: a fresh
digest leaves the good states only by meeting one of at most `2 · sha2Cnt + 1` digests or by
beginning with the root. -/
theorem sha2Charge_sim_hmsg_none {ρ : Bytes vp.params.n} {st : Sha2SimState vp}
    {E : (sha2ExtSpec vp).QueryCache} {l : List (Sha2SigQuery vp)}
    (hg : Sha2Good vp ρ ((st, E), l)) {r s : Bytes vp.params.n} {rest : List Byte}
    (hm : st.memo (.hmsg r s rest) = none)
    (hr : Sha2SimState.blockRoute vp st r s rest = none) :
    ∃ w : ℝ≥0∞,
      Pr{let z ← (sha2DTImpl vp (.inr (.inr (.hmsg r s rest)))).run ((st, E), l)}[
        ¬Sha2Good vp ρ z.2] ≤ w ∧
      ∀ z ∈ support ((sha2DTImpl vp (.inr (.inr (.hmsg r s rest)))).run ((st, E), l)),
        w + sha2Pot ((st, E), l).1.2 ≤ sha2Pot z.2.1.2 := by
  have hrun : (sha2DTImpl vp (.inr (.inr (.hmsg r s rest)))).run ((st, E), l) =
      (fun y => (y.1, ((sha2MemoUpd (sha2RevHUpd st r s rest y.1) (.hmsg r s rest) y.1, y.2),
        l))) <$> ((sha2ExtSpec vp).randomOracle (.inl (.hmsg r s rest))).run E := by
    rw [sha2DTImpl_run, sha2TImpl_false_role,
      sha2TImpl_run_role_of_simRole id _ (by exact sha2SimRole_hmsg_run_of_none hm hr),
      Functor.map_map]
    simp only [sha2StepLog, List.append_nil, id]
  rw [hrun]
  cases h₀ : E (.inl (.hmsg r s rest)) with
  | some v =>
      have hst : sha2RevHUpd st r s rest v = st := by
        unfold sha2RevHUpd
        split_ifs with hc
        · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hg.inv.digRevH r s rest v h₀ hc.1)
          change st.revH (r, s, v) = some x at hx
          rw [hx] at hc
          exact absurd hc.2 (by simp)
        · rfl
      rw [randomOracle_run_of_some h₀, map_pure]
      refine sha2Charge_of_forall (fun z hz => ?_) (fun z hz => ?_)
      · rw [(mem_support_pure_iff _ _).1 hz]
        simp only [hst]
        exact sha2Good_memo_add_of_src hg hm (Or.inl h₀) (fun _ _ _ h => by cases h)
      · rw [(mem_support_pure_iff _ _).1 hz]
  | none =>
      refine sha2Charge_of_draw (T := (sha2ExtSpec vp).Range (.inl (.hmsg r s rest)))
        (fun u => (u, ((sha2MemoUpd (sha2RevHUpd st r s rest u) (.hmsg r s rest) u,
          E.cacheQuery (.inl (.hmsg r s rest)) u), l)))
        (by rw [randomOracle_run_of_none h₀, Functor.map_map])
        (fun u => vp.params.n ≤ rest.length ∧
          ((∃ rest', vp.params.n ≤ rest'.length ∧ E (.inl (.hmsg r s rest')) = some u) ∨
            (∃ c < sha2MgfBlocks vp, (E (.inl (.hmsg r s (u.toList ++ mgfCounter c)))).isSome) ∨
            (∃ c < sha2MgfBlocks vp, rest = u.toList ++ mgfCounter c) ∨
            u.toList.take vp.params.n = ρ.toList))
        (sha2HmsgWeight E) (fun u hu => ?_) ?_ (fun u => ?_)
      · refine sha2Good_sim_hmsg_fresh hg hm hr h₀ u fun hn => ?_
        have hu' : ¬((∃ rest', vp.params.n ≤ rest'.length ∧ E (.inl (.hmsg r s rest')) = some u) ∨
            (∃ c < sha2MgfBlocks vp, (E (.inl (.hmsg r s (u.toList ++ mgfCounter c)))).isSome) ∨
            (∃ c < sha2MgfBlocks vp, rest = u.toList ++ mgfCounter c) ∨
            u.toList.take vp.params.n = ρ.toList) := fun h => hu ⟨hn, h⟩
        refine ⟨fun rest' hl h => hu' (Or.inl ⟨rest', hl, h⟩), fun c hc => ?_,
          fun c hc h => hu' (Or.inr (Or.inr (Or.inl ⟨c, hc, h⟩))),
          fun h => hu' (Or.inr (Or.inr (Or.inr h)))⟩
        by_contra h
        exact hu' (Or.inr (Or.inl ⟨c, hc, Option.ne_none_iff_isSome.1 h⟩))
      · refine (prEvent_mono_of_support _ _ (fun u =>
          u ∈ sha2RoleVal E '' sha2CntSet E ∨ u ∈ sha2RolePre '' sha2CntSet E ∨
            u = bytesOfList (sha2Dl vp) rest ∨ u.toList.take vp.params.n = ρ.toList)
          fun u _ hu => ?_).trans ?_
        · obtain ⟨-, hu⟩ := hu
          rcases hu with ⟨rest', -, h⟩ | ⟨c, -, h⟩ | ⟨c, -, h⟩ | h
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
      · exact sha2Pot_cacheQuery_hmsg u h₀

/-! ## The charge of every step -/

/-- A charge of `0` read off the step without the log: every outcome of the simulated world's
step, with the query logged, is good. -/
theorem sha2Charge_of_tImpl {ρ : Bytes vp.params.n} (t : (sha2SubSpec vp).Domain)
    (s : Sha2DState vp)
    (hg : ∀ y ∈ support ((sha2TImpl vp false t).run s.1),
      Sha2Good vp ρ (y.2, s.2 ++ sha2StepLog vp t)) :
    ∃ w : ℝ≥0∞, Pr{let z ← (sha2DTImpl vp t).run s}[¬Sha2Good vp ρ z.2] ≤ w ∧
      ∀ z ∈ support ((sha2DTImpl vp t).run s), w + sha2Pot s.1.2 ≤ sha2Pot z.2.1.2 := by
  refine sha2Charge_of_forall (fun z hz => ?_)
    (fun z hz => sha2Pot_mono (sha2Pot_le_of_mem_support_sha2DTImpl hz))
  rw [sha2DTImpl_run, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact hg y hy

/-- The outcomes of a step that queries one lazy oracle and maps its answer. -/
theorem mem_support_map_randomOracle_run_cases {α : Type} {t₀ : (sha2ExtSpec vp).Domain}
    {E : (sha2ExtSpec vp).QueryCache}
    (F : (sha2ExtSpec vp).Range t₀ → (sha2ExtSpec vp).QueryCache → α) {z : α}
    (hz : z ∈ support ((fun y => F y.1 y.2) <$> ((sha2ExtSpec vp).randomOracle t₀).run E)) :
    ∃ u, z = F u E ∧ E t₀ = some u ∨ z = F u (E.cacheQuery t₀ u) ∧ E t₀ = none := by
  rw [support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rcases mem_support_randomOracle_run_cases hy with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact ⟨y.1, Or.inl ⟨by simp only [h'], h⟩⟩
  · exact ⟨y.1, Or.inr ⟨by simp only [h'], h⟩⟩

/-- The signer's tweakable-hash step without the extra queries. -/
theorem sha2TImpl_false_sig_thash (s' k xs) (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp false (.inr (.inl (.thash s' k xs)))).run p = (fun y => (y.1, (p.1, y.2))) <$>
      ((sha2ExtSpec vp).randomOracle (.inl (.thash s' k xs))).run p.2 := by
  rw [sha2TImpl_false_sig]
  change _ <$> (simulateQ (sha2ExtSpec vp).romImpl (extRole vp (.thash s' k xs))).run p.2 = _
  rw [simulateQ_romImpl_extRole]
  rfl

/-- The signer's block step without the extra queries: the part of the block. -/
theorem sha2TImpl_false_sig_blk (x : Sha2HmsgIn vp) (c : ℕ) (hc : c < sha2MgfBlocks vp)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp false (.inr (.inl (.blk x c hc)))).run p = (fun y => (y.1, (p.1, y.2))) <$>
      ((sha2ExtSpec vp).randomOracle (.inr (.inl (x, c)))).run p.2 := by
  rw [sha2TImpl_false_sig]
  change _ <$> (simulateQ (sha2ExtSpec vp).romImpl (extBl vp (x, c))).run p.2 = _
  erw [simulateQ_romImpl_roQuery]
  rfl

/-- The signer's `PRF_msg` step without the extra queries. -/
theorem sha2TImpl_false_sig_outer (y : Sha2PrfIn vp)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp false (.inr (.inl (.outer y)))).run p = (fun y => (y.1, (p.1, y.2))) <$>
      ((sha2ExtSpec vp).randomOracle (.inr (.inr (.inr y)))).run p.2 := by
  rw [sha2TImpl_false_sig]
  change _ <$> (simulateQ (sha2ExtSpec vp).romImpl (extPr vp y)).run p.2 = _
  erw [simulateQ_romImpl_roQuery]
  rfl

/-- The signer's digest step without the extra queries changes nothing. -/
theorem sha2TImpl_false_sig_dig (x : Sha2HmsgIn vp)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp false (.inr (.inl (.dig x)))).run p =
      pure ((() : (sha2SubSpec vp).Range (.inr (.inl (.dig x)))), p) := by
  rw [sha2TImpl_false_sig]
  change _ <$> (simulateQ (sha2ExtSpec vp).romImpl (pure () :
    OracleComp (unifSpec + sha2ExtSpec vp) Unit)).run p.2 = _
  rw [simulateQ_pure, StateT.run_pure]
  exact map_pure _ _

/-- The signer's inner step without the extra queries changes nothing. -/
theorem sha2TImpl_false_sig_inner (y : Sha2PrfIn vp)
    (p : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2TImpl vp false (.inr (.inl (.inner y)))).run p =
      pure ((() : (sha2SubSpec vp).Range (.inr (.inl (.inner y)))), p) := by
  rw [sha2TImpl_false_sig]
  change _ <$> (simulateQ (sha2ExtSpec vp).romImpl (pure () :
    OracleComp (unifSpec + sha2ExtSpec vp) Unit)).run p.2 = _
  rw [simulateQ_pure, StateT.run_pure]
  exact map_pure _ _

/-- A charge of `0` for a simulator step whose outcomes, without the log, are good. -/
theorem sha2Charge_of_sim {ρ : Bytes vp.params.n} (j : Sha2Role vp) (st : Sha2SimState vp)
    (E : (sha2ExtSpec vp).QueryCache) (l : List (Sha2SigQuery vp))
    (hg : ∀ y ∈ support ((sha2TImpl vp true (.inr (.inr j))).run (st, E)),
      Sha2Good vp ρ (y.2, l)) :
    ∃ w : ℝ≥0∞, Pr{let z ← (sha2DTImpl vp (.inr (.inr j))).run ((st, E), l)}[
        ¬Sha2Good vp ρ z.2] ≤ w ∧
      ∀ z ∈ support ((sha2DTImpl vp (.inr (.inr j))).run ((st, E), l)),
        w + sha2Pot ((st, E), l).1.2 ≤ sha2Pot z.2.1.2 :=
  sha2Charge_of_tImpl _ _ fun y hy => by
    rw [show sha2StepLog vp (.inr (.inr j)) = [] from rfl, List.append_nil]
    exact hg y (by rwa [sha2TImpl_false_role] at hy)

/-- A simulator step answered from the memo keeps a good state. -/
theorem sha2Good_sim_pure {ρ : Bytes vp.params.n} {j : Sha2Role vp} {st : Sha2SimState vp}
    {E : (sha2ExtSpec vp).QueryCache} {l : List (Sha2SigQuery vp)}
    (hg : Sha2Good vp ρ ((st, E), l)) {v : (sha2RoleSpec vp).Range j}
    (h : (sha2SimRole vp j).run st = pure (v, st)) :
    ∀ y ∈ support ((sha2TImpl vp true (.inr (.inr j))).run (st, E)), Sha2Good vp ρ (y.2, l) := by
  intro y hy
  rw [sha2TImpl_run_role_of_pure (p := (st, E)) v h] at hy
  rw [show y.2 = (st, E) from congrArg Prod.snd ((mem_support_pure_iff _ _).1 hy)]
  exact hg

/-- A simulator step at a role it leaves uncounted and does not record keeps a good state. -/
theorem sha2Good_sim_uncounted {ρ : Bytes vp.params.n} {j : Sha2Role vp} {st : Sha2SimState vp}
    {E : (sha2ExtSpec vp).QueryCache} {l : List (Sha2SigQuery vp)}
    (hg : Sha2Good vp ρ ((st, E), l)) (hj : ¬Sha2Role.Counted vp j)
    (h : (sha2SimRole vp j).run st = extRole vp j >>= fun u => pure (u, st)) :
    ∀ y ∈ support ((sha2TImpl vp true (.inr (.inr j))).run (st, E)), Sha2Good vp ρ (y.2, l) := by
  intro y hy
  rw [sha2TImpl_run_role_of_simRole (p := (st, E)) (fun u => u) (fun _ => st) h] at hy
  obtain ⟨u, h'⟩ := mem_support_map_randomOracle_run_cases (fun u E' => (u, (st, E'))) hy
  rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · exact sha2Good_role_uncounted hg hj (Or.inl ⟨h', rfl⟩) l fun q hq => Or.inl hq
  · exact sha2Good_role_uncounted hg hj (Or.inr ⟨h', rfl⟩) l fun q hq => Or.inl hq

/-- The simulator's step at an `outer` string keeps a good state. -/
theorem sha2Good_sim_outer {ρ : Bytes vp.params.n} {st : Sha2SimState vp}
    {E : (sha2ExtSpec vp).QueryCache} {l : List (Sha2SigQuery vp)}
    (hg : Sha2Good vp ρ ((st, E), l)) (k : Bytes vp.params.n) (e : Bytes (sha2Dl vp)) :
    ∀ y ∈ support ((sha2TImpl vp true (.inr (.inr (.outer k e)))).run (st, E)),
      Sha2Good vp ρ (y.2, l) := by
  have hj : ∀ k' o msg, (Sha2Role.outer k e : Sha2Role vp) ≠ .inner k' o msg :=
    fun _ _ _ h => by cases h
  rcases hm : st.memo (.outer k e) with _ | v
  · rcases hr : st.revI (k, e) with _ | ⟨o, msg⟩
    · intro y hy
      rw [sha2TImpl_run_role_of_simRole (p := (st, E)) (fun u => u)
        (fun u => sha2MemoUpd st (.outer k e) u) (sha2SimRole_outer_run_of_none hm hr)] at hy
      obtain ⟨u, h'⟩ := mem_support_map_randomOracle_run_cases (t₀ := .inl (.outer k e))
        (fun (u : (sha2RoleSpec vp).Range (.outer k e)) E' =>
          (u, (sha2MemoUpd st (.outer k e) u, E'))) hy
      rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      · exact sha2Good_memo_add_of_src hg hm (Or.inl h') hj
      · exact sha2Good_memo_add_of_src (sha2Good_role_outer hg hr h' u) hm
          (Or.inl (QueryCache.cacheQuery_self _ _ _)) hj
    · intro y hy
      rw [sha2TImpl_run_role_of_query (p := (st, E)) (j := .outer k e)
        (t₀ := .inr (.inr (.inr ⟨k, o, msg⟩))) (fun (u : Bytes vp.params.n) => u)
        (fun u => sha2MemoUpd st (.outer k e) u) (sha2SimRole_outer_run_of_revI hm hr)] at hy
      obtain ⟨u, h'⟩ := mem_support_map_randomOracle_run_cases
        (t₀ := .inr (.inr (.inr ⟨k, o, msg⟩)))
        (fun (u : Bytes vp.params.n) E' => (u, (sha2MemoUpd st (.outer k e) u, E'))) hy
      have he := hg.inv.revI k e o msg hr
      rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      · exact sha2Good_memo_add_of_src (sha2Good_pr hg (Or.inl ⟨h', rfl⟩) l fun q hq => Or.inl hq)
          hm (Or.inr (Or.inr ⟨o, msg, he, h'⟩)) hj
      · exact sha2Good_memo_add_of_src (sha2Good_pr hg (Or.inr ⟨h', rfl⟩) l fun q hq => Or.inl hq)
          hm (Or.inr (Or.inr ⟨o, msg, (QueryCache.cacheQuery_of_ne _ _ (by simp)).trans he,
            QueryCache.cacheQuery_self _ _ _⟩)) hj
  · exact sha2Good_sim_pure hg (sha2SimRole_outer_run_of_memo hm)

/-- The simulator's step at the MGF1 string of a block it routes keeps a good state. -/
theorem sha2Good_sim_block {ρ : Bytes vp.params.n} {st : Sha2SimState vp}
    {E : (sha2ExtSpec vp).QueryCache} {l : List (Sha2SigQuery vp)}
    (hg : Sha2Good vp ρ ((st, E), l)) {x : Sha2HmsgIn vp} {d : Bytes (sha2Dl vp)} {c : ℕ}
    (hm : st.memo (sha2BlkRole vp x d c) = none) (hx : st.revH (x.1, x.2.1, d) = some x)
    (hc : c < sha2MgfBlocks vp)
    (h : (sha2SimRole vp (sha2BlkRole vp x d c)).run st =
      extBl vp (x, c) >>= fun a => extTl vp (x, c) >>= fun b =>
        pure (sha2BlkVal vp a b, sha2MemoUpd st (sha2BlkRole vp x d c) (sha2BlkVal vp a b))) :
    ∀ y ∈ support ((sha2TImpl vp true (.inr (.inr (sha2BlkRole vp x d c)))).run (st, E)),
      Sha2Good vp ρ (y.2, l) := by
  intro y hy
  rw [sha2TImpl_run_sim_block x c d st E h] at hy
  obtain ⟨a, ha, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
  obtain ⟨b, hb, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
  rw [show y.2 = _ from congrArg Prod.snd ((mem_support_pure_iff _ _).1 hy)]
  rcases mem_support_randomOracle_run_cases ha with ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩ <;>
  rcases mem_support_randomOracle_run_cases hb with ⟨h₂, h₂'⟩ | ⟨h₂, h₂'⟩
  · exact sha2Good_sim_route hg hm hx hc (Or.inl ⟨h₁, h₁'⟩) (Or.inl ⟨h₂, h₂'⟩)
  · exact sha2Good_sim_route hg hm hx hc (Or.inl ⟨h₁, h₁'⟩) (Or.inr ⟨h₂, h₂'⟩)
  · exact sha2Good_sim_route hg hm hx hc (Or.inr ⟨h₁, h₁'⟩) (Or.inl ⟨h₂, h₂'⟩)
  · exact sha2Good_sim_route hg hm hx hc (Or.inr ⟨h₁, h₁'⟩) (Or.inr ⟨h₂, h₂'⟩)

/-- **The deferred world charges leaving its good states to the potential** at the allowed
queries. -/
theorem sha2DTImpl_isChargedStep (ρ : Bytes vp.params.n) :
    IsChargedStep (sha2DTImpl vp) (Sha2Allowed vp ρ) (fun p => ¬Sha2Good vp ρ p)
      (fun p => sha2Pot p.1.2) where
  mono _ _ _ _ hz := sha2Pot_mono (sha2Pot_le_of_mem_support_sha2DTImpl hz)
  step t ht s hs := by
    obtain ⟨⟨st, E⟩, l⟩ := s
    have hg : Sha2Good vp ρ ((st, E), l) := not_not.1 hs
    rcases t with n | q | j
    · -- A uniform draw changes nothing.
      refine sha2Charge_of_tImpl _ _ fun y hy => ?_
      rw [show y.2 = (st, E) from sha2TImpl_unif_state (vp := vp) hy]
      simpa [sha2StepLog] using hg
    · cases q with
      | thash s' k xs =>
          refine sha2Charge_of_tImpl _ _ fun y hy => ?_
          rw [sha2TImpl_false_sig_thash] at hy
          obtain ⟨u, h⟩ := mem_support_map_randomOracle_run_cases
            (fun u E' => (u, (st, E'))) hy
          rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact sha2Good_role_uncounted hg (j₀ := .thash s' k xs) (by simp [Sha2Role.Counted])
              (Or.inl ⟨h, rfl⟩) _ fun q hq => by
                rcases List.mem_append.1 hq with hq | hq
                · exact Or.inl hq
                · obtain rfl := List.mem_singleton.1 hq
                  exact Or.inr trivial
          · exact sha2Good_role_uncounted hg (j₀ := .thash s' k xs) (by simp [Sha2Role.Counted])
              (Or.inr ⟨h, rfl⟩) _ fun q hq => by
                rcases List.mem_append.1 hq with hq | hq
                · exact Or.inl hq
                · obtain rfl := List.mem_singleton.1 hq
                  exact Or.inr trivial
      | dig x =>
          refine sha2Charge_of_tImpl _ _ fun y hy => ?_
          rw [sha2TImpl_false_sig_dig] at hy
          rw [show y.2 = (st, E) from congrArg Prod.snd ((mem_support_pure_iff _ _).1 hy)]
          refine ⟨hg.bad, hg.inv, hg.haz, fun q hq => ?_⟩
          rcases List.mem_append.1 hq with hq | hq
          · exact hg.log q hq
          · obtain rfl := List.mem_singleton.1 hq
            exact ht
      | inner y =>
          refine sha2Charge_of_tImpl _ _ fun y' hy => ?_
          rw [sha2TImpl_false_sig_inner] at hy
          rw [show y'.2 = (st, E) from congrArg Prod.snd ((mem_support_pure_iff _ _).1 hy)]
          refine ⟨hg.bad, hg.inv, hg.haz, fun q hq => ?_⟩
          rcases List.mem_append.1 hq with hq | hq
          · exact hg.log q hq
          · obtain rfl := List.mem_singleton.1 hq
            trivial
      | blk x c hc =>
          refine sha2Charge_of_tImpl _ _ fun y hy => ?_
          rw [sha2TImpl_false_sig_blk] at hy
          obtain ⟨u, h⟩ := mem_support_map_randomOracle_run_cases
            (fun u E' => (u, (st, E'))) hy
          rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact sha2Good_bl hg hc ht (Or.inl ⟨h, rfl⟩)
          · exact sha2Good_bl hg hc ht (Or.inr ⟨h, rfl⟩)
      | outer y =>
          refine sha2Charge_of_tImpl _ _ fun y' hy => ?_
          rw [sha2TImpl_false_sig_outer] at hy
          obtain ⟨u, h⟩ := mem_support_map_randomOracle_run_cases
            (fun u E' => (u, (st, E'))) hy
          have hl : ∀ E', ∀ q ∈ l ++ sha2StepLog vp (.inr (.inl (.outer y))),
              q ∈ l ∨ Sha2LogOk vp ρ E' q := fun E' q hq => by
            rcases List.mem_append.1 hq with hq | hq
            · exact Or.inl hq
            · obtain rfl := List.mem_singleton.1 hq
              exact Or.inr trivial
          rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact sha2Good_pr hg (Or.inl ⟨h, rfl⟩) _ (hl E)
          · exact sha2Good_pr hg (Or.inr ⟨h, rfl⟩) _ (hl _)
    · have hsim := fun j hj => sha2Charge_of_sim (ρ := ρ) j st E l hj
      cases j with
      | thash s' k xs =>
          refine hsim _ (sha2Good_sim_uncounted hg (by simp [Sha2Role.Counted]) ?_)
          change (fun u => (u, st)) <$> extRole vp (.thash s' k xs) = _
          rw [map_eq_bind_pure_comp]
          rfl
      | other x =>
          refine hsim _ (sha2Good_sim_uncounted hg (by simp [Sha2Role.Counted]) ?_)
          change (fun u => (u, st)) <$> extRole vp (.other x) = _
          rw [map_eq_bind_pure_comp]
          rfl
      | inner k o msg => exact sha2Charge_sim_inner hg k o msg
      | outer k e => exact hsim _ (sha2Good_sim_outer hg k e)
      | hmsg r s' rest =>
          rcases hm : st.memo (.hmsg r s' rest) with _ | v
          · rcases hr : Sha2SimState.blockRoute vp st r s' rest with _ | ⟨x, c⟩
            · exact sha2Charge_sim_hmsg_none hg hm hr
            · have hr' := hr
              obtain ⟨⟨d, c'⟩, hp, hx⟩ := Option.bind_eq_some_iff.1 hr'
              obtain ⟨x', hx', hxe⟩ := Option.map_eq_some_iff.1 hx
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxe
              obtain ⟨hc, rfl⟩ := sha2BlockParse_eq_some hp
              obtain ⟨rfl, rfl, -⟩ := hg.inv.revH _ _ _ _ hx'
              exact hsim (sha2BlkRole vp x' d c') (sha2Good_sim_block hg hm hx' hc
                (sha2SimRole_hmsg_run_of_route hm hr))
          · exact hsim _ (sha2Good_sim_pure hg (sha2SimRole_hmsg_run_of_memo hm))

end SLHDSA.Security
