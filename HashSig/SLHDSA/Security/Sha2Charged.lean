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

end SLHDSA.Security
