/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Typed
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# The simulated world of the SHA-2 roles against the routed adversary

The routed world `sha2RoutedWorld` answers the common interface of the SHA-2 experiment with the
typed random oracle of the three-oracle scheme and a router (`handlerRouterImpl`) that runs each
role query through the simulator `sha2SimRole` on top of `sha2TypedExtImpl`, with the simulator
state and the private table in the router's state. It is the experiment that the routed
adversary `UnforgeableAdversary.route` plays against the random-oracle scheme.

* `map_sha2RoutedWorld_run_evalDistEq`: at every query of the common interface, the routed
  world, read through `sha2RoutedProj` (the simulator state, and the private table merged into
  the typed caches), has the law of the simulated world over the touching oracle
  `sha2TouchSimWorld`. Uniform draws agree exactly, signer queries through
  `run_simulateQ_sha2TypedExtWorld_sigBase_subImpl` (the signer's hash reads in the typed world
  are the typed random oracle in law), and role queries through `map_sha2RoutedWorld_run_role`.
* `map_run_simulateQ_sha2RoutedWorld`: the same for every program of the common interface.

The `H_msg` case needs at least one MGF1 block, `0 < sha2MgfBlocks vp`.
-/

public section

open OracleComp OracleSpec SignatureAlg

namespace SLHDSA.Security

open Concrete

variable (vp : ValidatedParams)

/-! ## The router and the worlds -/

/-- **The router of the simulated world**: a role query runs the simulator, its queries of the
oracles of the simulated world answered by the typed oracles and a private table
(`sha2TypedExtImpl`); the state holds the simulator's state and the private table. -/
@[expose] noncomputable def sha2Router :
    QueryImpl (sha2RoleSpec vp) (StateT (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)
      (OracleComp (unifSpec + hashSpec (sha2Core vp)))) where
  toFun j := StateT.mk fun s => (fun z => (z.1.1, (z.1.2, z.2))) <$>
    (simulateQ (sha2TypedExtImpl vp) ((sha2SimRole vp j).run s.1)).run s.2

/-- A role query of the router runs the simulator of the role on the typed world. -/
theorem sha2Router_apply_run (j : Sha2Role vp) (s : Sha2SimState vp × (sha2ExtSpec vp).QueryCache) :
    (sha2Router vp j).run s = (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (sha2TypedExtImpl vp) ((sha2SimRole vp j).run s.1)).run s.2 := rfl

/-- The typed world on the common interface, holding the router. -/
@[expose] noncomputable def sha2RoutedWorld :
    QueryImpl (sha2CommonSpec vp) (StateT ((hashSpec (sha2Core vp)).QueryCache ×
      (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)) ProbComp) :=
  handlerRouterImpl (hashSpec (sha2Core vp)).romImpl (sha2Router vp)

/-- The simulated world without the signer's extra queries, over the touched world. -/
@[expose] noncomputable def sha2TouchSimWorld :
    QueryImpl (sha2SubSpec vp) (StateT (Sha2SimState vp × (sha2ExtSpec vp).QueryCache) ProbComp) :=
  ((sha2TouchWorld vp).mapStateTBase (sha2SimImpl vp false)).flattenStateT

/-- The state of the simulated world that a state of the routed world makes up: the simulator's
state, and the merged cache of the private table and the typed cache. -/
@[expose] def sha2RoutedProj (q : (hashSpec (sha2Core vp)).QueryCache ×
    (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)) :
    Sha2SimState vp × (sha2ExtSpec vp).QueryCache :=
  (q.2.1, sha2Merge vp (q.2.2, q.1))

/-- The signer's answers, over the oracles of the simulated world. -/
@[expose] noncomputable def sha2SigBaseImpl :
    QueryImpl (sha2SigSpec vp) (OracleComp (unifSpec + sha2ExtSpec vp)) where
  toFun q := sha2SigBase vp q

/-- A signer query is the signer's program for it. -/
theorem sha2SigBaseImpl_apply (q : Sha2SigQuery vp) : sha2SigBaseImpl vp q = sha2SigBase vp q :=
  rfl

variable {vp}

/-! ## The role queries -/

/-- **A role query**: the routed world and the simulated world agree in law through the
projection. -/
theorem map_sha2RoutedWorld_run_role (j : Sha2Role vp)
    (q : (hashSpec (sha2Core vp)).QueryCache × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)) :
    Prod.map id (sha2RoutedProj vp) <$> (sha2RoutedWorld vp (.inr (.inr j))).run q =ᵈ
      ((sha2TouchSimWorld vp ∘ₛ sha2SubCommonImpl vp) (.inr (.inr j))).run
        (sha2RoutedProj vp q) := by
  obtain ⟨c, st, pv⟩ := q
  have hL := (map_run_simulateQ_sha2TypedExtWorld ((sha2SimRole vp j).run st) (pv, c)).map
    (fun y => (y.1.1, (y.1.2, y.2)))
  rw [sha2TypedExtWorld, simulateQ_flattenStateT_run,
    ← QueryImpl.simulateQ_mapStateTBase_run] at hL
  refine EvalDistEq.trans ?_ (hL.trans ?_)
  · simp only [sha2RoutedWorld, handlerRouterImpl_apply, sha2Router, StateT.run_mk,
      simulateQ_map, StateT.run_map, Functor.map_map, bind_pure_comp]
    exact EvalDistEq.rfl
  · simp only [QueryImpl.apply_compose, sha2SubCommonImpl, sha2TouchSimWorld, sha2RoutedProj]
    erw [simulateQ_spec_query]
    rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
    exact EvalDistEq.rfl

/-! ## The typed queries and the uniform draws -/

/-- **A typed query**: if the simulated world answers the typed query `t` by a program `Y` over
the oracles of the simulated world, leaving the simulator's state alone, and `Y` is the typed
query in the typed world, then the routed world and the simulated world agree in law through the
projection. -/
theorem map_sha2RoutedWorld_run_typed (t : (hashSpec (sha2Core vp)).Domain)
    (Y : OracleComp (unifSpec + sha2ExtSpec vp) ((hashSpec (sha2Core vp)).Range t))
    (hV : ∀ st E, ((sha2TouchSimWorld vp ∘ₛ sha2SubCommonImpl vp) (.inr (.inl t))).run (st, E) =
      (fun z => (z.1, (st, z.2))) <$> (simulateQ (sha2TouchWorld vp) Y).run E)
    (hY : ∀ pv c, (simulateQ (sha2TypedExtWorld vp) Y).run (pv, c) =ᵈ
      (fun z => (z.1, (pv, z.2))) <$> ((hashSpec (sha2Core vp)).randomOracle t).run c)
    (q : (hashSpec (sha2Core vp)).QueryCache × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)) :
    Prod.map id (sha2RoutedProj vp) <$> (sha2RoutedWorld vp (.inr (.inl t))).run q =ᵈ
      ((sha2TouchSimWorld vp ∘ₛ sha2SubCommonImpl vp) (.inr (.inl t))).run
        (sha2RoutedProj vp q) := by
  obtain ⟨c, st, pv⟩ := q
  rw [sha2RoutedProj, hV]
  refine EvalDistEq.trans ?_ (((map_run_simulateQ_sha2TypedExtWorld Y (pv, c)).trans
    (EvalDistEq.refl _)).map (fun z => (z.1, (st, z.2))))
  refine EvalDistEq.trans ?_ (((hY pv c).map (Prod.map id (sha2Merge vp))).map
    (fun z => (z.1, (st, z.2)))).symm
  simp only [sha2RoutedWorld, handlerRouterImpl_apply, StateT.run_mk, Functor.map_map]
  exact EvalDistEq.rfl

/-- A signer query in the simulated world without extra queries leaves the simulator's state
alone. -/
theorem sha2TouchSimWorld_compose_ofLift_run (q : Sha2SigQuery vp) (st : Sha2SimState vp)
    (E : (sha2ExtSpec vp).QueryCache) :
    ((sha2TouchSimWorld vp ∘ₛ
        QueryImpl.ofLift (sha2SigSpec vp) (OracleComp (sha2SubSpec vp))) q).run (st, E) =
      Prod.map id (fun E => (st, E)) <$>
        ((sha2TouchWorld vp ∘ₛ sha2SigBaseImpl vp) q).run E := by
  rw [QueryImpl.apply_compose, QueryImpl.ofLift_apply]
  erw [simulateQ_spec_query]
  change ((((sha2TouchWorld vp).mapStateTBase (sha2SimImpl vp false)).flattenStateT)
    (.inr (.inl q))).run (st, E) = _
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run, QueryImpl.apply_compose]
  simp only [sha2SimImpl, sha2SigBaseImpl, Bool.false_eq_true, ↓reduceIte, pure_bind,
    liftM, monadLift, MonadLift.monadLift, StateT.run_lift, bind_pure_comp]
  rw [simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

/-- **The signer's program in the simulated world** leaves the simulator's state alone and runs
its answers over the oracles of the simulated world. -/
theorem run_simulateQ_sha2TouchSimWorld_ofLift {α : Type} (P : OracleComp (sha2SigSpec vp) α)
    (st : Sha2SimState vp) (E : (sha2ExtSpec vp).QueryCache) :
    (simulateQ (sha2TouchSimWorld vp)
        (simulateQ (QueryImpl.ofLift (sha2SigSpec vp) (OracleComp (sha2SubSpec vp))) P)).run
          (st, E) =
      (fun z => (z.1, (st, z.2))) <$>
        (simulateQ (sha2TouchWorld vp) (simulateQ (sha2SigBaseImpl vp) P)).run E := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  exact (map_run_simulateQ_eq_of_query_map_eq _ _ (fun E => (st, E))
    (fun q E => (sha2TouchSimWorld_compose_ofLift_run q st E).symm) P E).symm

/-! ## The signer's programs over the typed oracles -/

section repeatedRead

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} [∀ t, SampleableType (spec.Range t)]

/-- **Repeated reads of one point.** Reading the same point of a lazy random oracle once per element
of a nonempty list is reading it once. -/
theorem run_simulateQ_romImpl_list_mapM_map_roQuery {α β : Type} (t : ι)
    (g : α → spec.Range t → β) (a : α) (l : List α) (c : spec.QueryCache) :
    (simulateQ spec.romImpl ((a :: l).mapM fun x => g x <$> roQuery (spec := spec) t)).run c =ᵈ
      (fun z => ((a :: l).map (g · z.1), z.2)) <$> (spec.randomOracle t).run c := by
  rw [List.mapM_cons, simulateQ_bind, StateT.run_bind, simulateQ_map, StateT.run_map,
    simulateQ_romImpl_roQuery, bind_map_left, map_eq_bind_pure_comp]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  have hc := cache_apply_of_mem_support_randomOracle_run hz
  have hl : (l.mapM fun x => g x <$> roQuery (spec := spec) t) =
      l.mapM fun x => roQuery (spec := spec) t >>= fun u => pure (g x u) := by
    simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [simulateQ_bind, StateT.run_bind, hl]
  refine ((run_simulateQ_romImpl_mapM_roQuery_of_cached (fun x u => pure (g x u)) l hc).bind_left
    _).trans ?_
  simp [List.mapM_pure]

end repeatedRead

variable (vp) in
/-- The signer's answers over the typed oracles: the typed tweakable hash, the part of the typed
`H_msg` value, the typed `PRF_msg`. -/
@[expose] noncomputable def sha2SigTypedImpl :
    QueryImpl (sha2SigSpec vp) (OracleComp (unifSpec + hashSpec (sha2Core vp))) where
  toFun
  | .thash s k xs => sha2ThashVal vp <$> typedQuery vp (sha2ThashIdx vp s k xs)
  | .dig _ => pure ()
  | .blk x c _ => (fun v => sha2HmsgPart vp c (sha2HmsgVal vp x v)) <$>
      typedQuery vp (sha2HmsgIdx vp x)
  | .inner _ => pure ()
  | .outer y => sha2PrfVal vp <$> typedQuery vp (.inr y)

/-- The typed signer reads a tweakable hash from the typed tweakable hash. -/
theorem sha2SigTypedImpl_apply_thash (s : (sha2Core vp).PkSeed) (k : (sha2Core vp).AdrsKey)
    (xs : List (sha2Core vp).Y) :
    sha2SigTypedImpl vp (.thash s k xs) =
      sha2ThashVal vp <$> typedQuery vp (sha2ThashIdx vp s k xs) := rfl

/-- A lifted program leaves the private table alone. -/
theorem run_liftM_stateT {σ α : Type} {ι' : Type} {spec' : OracleSpec ι'}
    (oa : OracleComp spec' α) (s : σ) :
    (liftM oa : StateT σ (OracleComp spec') α).run s = (fun a => (a, s)) <$> oa := by
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift, bind_pure_comp]

/-- A signer's answer over the oracles of the simulated world, run over the typed oracles, is its
answer over the typed oracles, the private table unchanged. -/
theorem run_simulateQ_sha2TypedExtImpl_sha2SigBase (q : Sha2SigQuery vp)
    (pv : (sha2ExtSpec vp).QueryCache) :
    (simulateQ (sha2TypedExtImpl vp) (sha2SigBase vp q)).run pv =
      (fun a => (a, pv)) <$> sha2SigTypedImpl vp q := by
  cases q with
  | thash s k xs =>
      exact (congrArg (StateT.run · pv) (simulateQ_HasQuery_query (impl := sha2TypedExtImpl vp)
        (.inr (.inl (.thash s k xs))))).trans (run_liftM_stateT _ pv)
  | dig x => simp [sha2SigBase, sha2SigTypedImpl]; rfl
  | blk x c hc =>
      refine (congrArg (StateT.run · pv) (simulateQ_HasQuery_query (impl := sha2TypedExtImpl vp)
        (.inr (.inr (.inl (x, c)))))).trans ?_
      change StateT.run (if c < sha2MgfBlocks vp then _ else _) pv = _
      simp only [hc, ↓reduceIte]
      exact run_liftM_stateT _ pv
  | inner y => simp [sha2SigBase, sha2SigTypedImpl]; rfl
  | outer y =>
      exact (congrArg (StateT.run · pv) (simulateQ_HasQuery_query (impl := sha2TypedExtImpl vp)
        (.inr (.inr (.inr (.inr y)))))).trans (run_liftM_stateT _ pv)

/-- **The signer's program over the typed oracles.** A program of signer queries, answered over
the oracles of the simulated world and run over the typed oracles, is answered over the typed
oracles, the private table unchanged. -/
theorem run_simulateQ_sha2TypedExtImpl_sigBase {α : Type} (P : OracleComp (sha2SigSpec vp) α)
    (pv : (sha2ExtSpec vp).QueryCache) :
    (simulateQ (sha2TypedExtImpl vp) (simulateQ (sha2SigBaseImpl vp) P)).run pv =
      (fun a => (a, pv)) <$> simulateQ (sha2SigTypedImpl vp) P := by
  induction P using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      erw [run_simulateQ_sha2TypedExtImpl_sha2SigBase q pv]
      rw [bind_map_left]
      exact bind_congr fun a => ih a

/-- Equal computations are equal in law. -/
theorem evalDistEq_of_eq' {ι' α : Type} {spec' : OracleSpec ι'} [OracleSpec.AnswerMeasure spec']
    {mx my : OracleComp spec' α} (h : mx = my) : mx =ᵈ my :=
  h ▸ EvalDistEq.rfl

/-- **The signer's typed programs are the typed queries in law**: answering the signer queries of
a typed query over the typed oracles, in the random oracle model of the typed oracles, has the
law of the typed query. -/
theorem run_simulateQ_romImpl_sigTyped_subImpl (hB : 0 < sha2MgfBlocks vp)
    (t : (hashSpec (sha2Core vp)).Domain) (c : (hashSpec (sha2Core vp)).QueryCache) :
    (simulateQ (hashSpec (sha2Core vp)).romImpl
        (simulateQ (sha2SigTypedImpl vp) (sha2SubImpl vp t))).run c =ᵈ
      ((hashSpec (sha2Core vp)).randomOracle t).run c := by
  rcases t with (⟨s, k, xs⟩ | ⟨r, s, root, msg⟩) | y
  · have h1 : (simulateQ (hashSpec (sha2Core vp)).romImpl
        (sha2ThashVal vp <$> typedQuery vp (sha2ThashIdx vp s k xs))).run c =
        ((hashSpec (sha2Core vp)).randomOracle (sha2ThashIdx vp s k xs)).run c := by
      rw [simulateQ_map, StateT.run_map, simulateQ_romImpl_roQuery]
      exact id_map _
    exact evalDistEq_of_eq' ((congrArg (fun X => (simulateQ (hashSpec (sha2Core vp)).romImpl X).run
      c) (simulateQ_HasQuery_query (impl := sha2SigTypedImpl vp) (.thash s k xs))).trans h1)
  · set x : Sha2HmsgIn vp := (r, s, root, msg)
    have hp : simulateQ (sha2SigTypedImpl vp) (sha2SubImpl vp (.inl (.hmsg r s root msg))) =
        pure () >>= fun _ => (List.range (sha2MgfBlocks vp)).mapM (fun a =>
          (fun v => (sha2HmsgPart vp a (sha2HmsgVal vp x v)).toList) <$>
            typedQuery vp (sha2HmsgIdx vp x)) >>= fun bs =>
              pure (bytesOfList vp.params.m bs.flatten) := by
      simp only [sha2SubImpl, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure, sigBlkQuery,
        simulateQ_HasQuery_query]
      rw [List.mapM_subtype (g := fun a =>
        (fun v => (sha2HmsgPart vp a (sha2HmsgVal vp x v)).toList) <$>
          typedQuery vp (sha2HmsgIdx vp x)) fun a h => rfl, List.unattach_attach]
      rfl
    obtain ⟨B', hB'⟩ : ∃ B', sha2MgfBlocks vp = B' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hB).symm⟩
    rw [hp, pure_bind, simulateQ_bind, StateT.run_bind]
    have hr := run_simulateQ_romImpl_list_mapM_map_roQuery (spec := hashSpec (sha2Core vp))
      (sha2HmsgIdx vp x) (fun a v => (sha2HmsgPart vp a (sha2HmsgVal vp x v)).toList) 0
      ((List.range B').map Nat.succ) c
    rw [← List.range_succ_eq_map, ← hB'] at hr
    refine (hr.bind_left _).trans (evalDistEq_of_eq' ?_)
    simp only [bind_map_left, simulateQ_pure, StateT.run_pure, bytesOfList_flatten_sha2HmsgPart]
    rw [bind_pure_comp]
    exact id_map _
  · have hp : simulateQ (sha2SigTypedImpl vp) (sha2SubImpl vp (.inr y)) =
        pure () >>= fun _ => sha2PrfVal vp <$> typedQuery vp (.inr y) := by
      simp only [sha2SubImpl]
      rfl
    have h1 : (simulateQ (hashSpec (sha2Core vp)).romImpl
        (sha2PrfVal vp <$> typedQuery vp (.inr y))).run c =
        ((hashSpec (sha2Core vp)).randomOracle (.inr y)).run c := by
      rw [simulateQ_map, StateT.run_map, simulateQ_romImpl_roQuery]
      exact id_map _
    exact evalDistEq_of_eq' ((congrArg (fun X => (simulateQ (hashSpec (sha2Core vp)).romImpl X).run
      c) (hp.trans (pure_bind _ _))).trans h1)

/-- A typed query in the typed world on the oracles of the simulated world, answered by the
signer's program, is the typed query in law, the private table unchanged. -/
theorem run_simulateQ_sha2TypedExtWorld_sigBase_subImpl (hB : 0 < sha2MgfBlocks vp)
    (t : (hashSpec (sha2Core vp)).Domain) (pv : (sha2ExtSpec vp).QueryCache)
    (c : (hashSpec (sha2Core vp)).QueryCache) :
    (simulateQ (sha2TypedExtWorld vp) (simulateQ (sha2SigBaseImpl vp) (sha2SubImpl vp t))).run
        (pv, c) =ᵈ
      (fun z => (z.1, (pv, z.2))) <$> ((hashSpec (sha2Core vp)).randomOracle t).run c := by
  rw [sha2TypedExtWorld, simulateQ_flattenStateT_run, ← QueryImpl.simulateQ_mapStateTBase_run,
    run_simulateQ_sha2TypedExtImpl_sigBase, simulateQ_map, StateT.run_map, bind_map_left]
  simp only [bind_pure_comp]
  exact (run_simulateQ_romImpl_sigTyped_subImpl hB t c).map _

/-- A uniform draw: the routed world and the simulated world agree through the projection. -/
theorem map_sha2RoutedWorld_run_unif (n : ℕ)
    (q : (hashSpec (sha2Core vp)).QueryCache × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)) :
    Prod.map id (sha2RoutedProj vp) <$> (sha2RoutedWorld vp (.inl n)).run q =
      ((sha2TouchSimWorld vp ∘ₛ sha2SubCommonImpl vp) (.inl n)).run (sha2RoutedProj vp q) := by
  obtain ⟨c, st, pv⟩ := q
  simp only [sha2RoutedWorld, handlerRouterImpl_apply, StateT.run_mk, QueryImpl.apply_compose,
    sha2SubCommonImpl, sha2RoutedProj]
  erw [simulateQ_spec_query]
  rw [sha2TouchSimWorld, QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp [sha2SimImpl, sha2TouchWorld, sha2TouchImpl, Functor.map_map, unifFwdImpl,
    QueryImpl.liftTarget]
  rfl

/-- **The routed world agrees in law with the simulated world without extra queries at every
query of the common interface**, through the projection. -/
theorem map_sha2RoutedWorld_run_evalDistEq (hB : 0 < sha2MgfBlocks vp)
    (u : (sha2CommonSpec vp).Domain)
    (q : (hashSpec (sha2Core vp)).QueryCache × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)) :
    Prod.map id (sha2RoutedProj vp) <$> (sha2RoutedWorld vp u).run q =ᵈ
      ((sha2TouchSimWorld vp ∘ₛ sha2SubCommonImpl vp) u).run (sha2RoutedProj vp q) := by
  rcases u with n | t | j
  · rw [map_sha2RoutedWorld_run_unif]
  · refine map_sha2RoutedWorld_run_typed t _ (fun st E => ?_)
      (run_simulateQ_sha2TypedExtWorld_sigBase_subImpl hB t) q
    rw [QueryImpl.apply_compose]
    exact run_simulateQ_sha2TouchSimWorld_ofLift _ st E
  · exact map_sha2RoutedWorld_run_role j q

/-- **The routed world is the simulated world without extra queries in law**, through the
projection, on every program of the common interface. -/
theorem map_run_simulateQ_sha2RoutedWorld (hB : 0 < sha2MgfBlocks vp) {α : Type}
    (oa : OracleComp (sha2CommonSpec vp) α)
    (q : (hashSpec (sha2Core vp)).QueryCache × (Sha2SimState vp × (sha2ExtSpec vp).QueryCache)) :
    Prod.map id (sha2RoutedProj vp) <$> (simulateQ (sha2RoutedWorld vp) oa).run q =ᵈ
      (simulateQ (sha2TouchSimWorld vp) (simulateQ (sha2SubCommonImpl vp) oa)).run
        (sha2RoutedProj vp q) := by
  rw [← QueryImpl.simulateQ_compose]
  exact evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq _ _ _
    (map_sha2RoutedWorld_run_evalDistEq hB) oa q

end SLHDSA.Security
