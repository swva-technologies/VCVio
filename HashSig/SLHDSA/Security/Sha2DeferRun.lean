/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Hazard

/-!
# The deferred SHA-2 world as one stateful handler

`sha2DTImpl` is the simulated world without the signer's extra queries (`sha2TImpl vp false`)
that also keeps the log of the signer queries. Its runs are those of the deferred world
`sha2DeferImpl` with the oracles answered by the lazy random oracles
(`run_simulateQ_sha2DTImpl`).
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.Security

open Concrete

variable (vp : ValidatedParams)

/-- The state of the deferred world: the simulator's state, the oracles' cache and the log of the
signer queries. -/
abbrev Sha2DState := (Sha2SimState vp × (sha2ExtSpec vp).QueryCache) × List (Sha2SigQuery vp)

/-- **The deferred world** as a handler over uniform draws: a step of the simulated world without
the extra queries, with the signer queries logged. -/
@[expose] noncomputable def sha2DTImpl :
    QueryImpl (sha2SubSpec vp) (StateT (Sha2DState vp) ProbComp) where
  toFun t := StateT.mk fun p =>
    (fun z => (z.1, (z.2, p.2 ++ sha2StepLog vp t))) <$> (sha2TImpl vp false t).run p.1

variable {vp}

/-- A step of the deferred world. -/
theorem sha2DTImpl_run (t : (sha2SubSpec vp).Domain) (p : Sha2DState vp) :
    (sha2DTImpl vp t).run p =
      (fun z => (z.1, (z.2, p.2 ++ sha2StepLog vp t))) <$> (sha2TImpl vp false t).run p.1 := rfl

/-- **The runs of the deferred world**: those of `sha2DeferImpl` with the oracles answered by the
lazy random oracles, the state rearranged. -/
theorem run_simulateQ_sha2DTImpl {α : Type} (oa : OracleComp (sha2SubSpec vp) α)
    (s : Sha2SimState vp) (E : (sha2ExtSpec vp).QueryCache) (l : List (Sha2SigQuery vp)) :
    (simulateQ (sha2DTImpl vp) oa).run ((s, E), l) =
      (fun z => (z.1.1, ((z.1.2.1, z.2), z.1.2.2))) <$>
        (simulateQ (sha2ExtSpec vp).romImpl ((simulateQ (sha2DeferImpl vp) oa).run (s, l))).run E
    := by
  induction oa using OracleComp.inductionOn generalizing s E l with
  | pure a => simp
  | query_bind t k ih =>
    have e₁ : (simulateQ (sha2DTImpl vp)
        (liftM (OracleSpec.query t) >>= k : OracleComp (sha2SubSpec vp) α)).run ((s, E), l) =
        (sha2DTImpl vp t).run ((s, E), l) >>= fun p =>
          (simulateQ (sha2DTImpl vp) (k p.1)).run p.2 := by
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have e₂ : (simulateQ (sha2DeferImpl vp)
        (liftM (OracleSpec.query t) >>= k : OracleComp (sha2SubSpec vp) α)).run (s, l) =
        (sha2DeferImpl vp t).run (s, l) >>= fun p =>
          (simulateQ (sha2DeferImpl vp) (k p.1)).run p.2 := by
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [e₁, e₂, sha2DTImpl_run, sha2DeferImpl_run, sha2TImpl_run]
    simp only [bind_map_left, map_bind, simulateQ_bind, StateT.run_bind, Functor.map_map]
    refine bind_congr fun z => ?_
    exact ih _ _ _ _

end SLHDSA.Security
