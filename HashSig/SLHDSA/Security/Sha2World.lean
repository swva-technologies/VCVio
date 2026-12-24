/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Roles

/-!
# The role world on the common interface

The run of `sha2RoleScheme` against an adversary over the role oracles, in the random oracle model
of the roles, is a run of one program over the common interface
`unifSpec + (hashSpec (sha2Core vp) + sha2RoleSpec vp)`: the experiment of `romScheme` lifted to
the common interface, against the same adversary with its role queries on the right summand. The
handler `sha2W1Impl` answers a typed query of the scheme by evaluating it over the roles
(`sha2RoleHashImpl`) in the random oracle model of the roles, and a role query of the adversary by
that random oracle.

Stated this way, each typed query of the scheme, `H_msg` with its chain of `hmsg` queries and
`PRF_msg` with its two HMAC queries, is one step of the handler, which the comparison with the
simulated world needs.

## Main statements

* `sha2CommonImpl`: the evaluation of the common interface over the roles.
* `run_simulateQ_sha2W1Impl_eq`: the run of `sha2RoleScheme` in the random oracle model of the
  roles is the run of the lifted experiment under `sha2W1Impl`.
-/

public section

open OracleComp OracleSpec SignatureAlg

namespace SLHDSA.Security

open Concrete

variable (vp : ValidatedParams)

/-- The common interface: uniform draws, the typed queries of the scheme, and the roles. -/
abbrev sha2CommonSpec := unifSpec + (hashSpec (sha2Core vp) + sha2RoleSpec vp)

/-- **The common interface evaluated over the roles**: uniform draws and role queries pass
through, a typed query is evaluated by `sha2RoleHashImpl`. -/
@[expose] noncomputable def sha2CommonImpl :
    QueryImpl (sha2CommonSpec vp) (OracleComp (unifSpec + sha2RoleSpec vp)) where
  toFun
  | .inl n => (query (spec := unifSpec + sha2RoleSpec vp) (.inl n) : OracleComp _ (Fin (n + 1)))
  | .inr (.inl t) => sha2RoleHashImpl vp t
  | .inr (.inr j) =>
      (query (spec := unifSpec + sha2RoleSpec vp) (.inr j) :
        OracleComp _ ((sha2RoleSpec vp).Range j))

/-- The common interface passes a uniform draw through. -/
theorem sha2CommonImpl_apply_inl (n : ℕ) :
    sha2CommonImpl vp (.inl n) =
      (query (spec := unifSpec + sha2RoleSpec vp) (.inl n) : OracleComp _ (Fin (n + 1))) := rfl

/-- **The role world on the common interface**: the random oracle model of the roles, through
`sha2CommonImpl`. -/
@[expose] noncomputable def sha2W1Impl :
    QueryImpl (sha2CommonSpec vp) (StateT (sha2RoleSpec vp).QueryCache ProbComp) :=
  (sha2RoleSpec vp).romImpl ∘ₛ sha2CommonImpl vp

variable {vp}

/-- Lifting the typed queries to the common interface, then evaluating over the roles, is
`sha2RoleImpl`. -/
theorem sha2CommonImpl_compose_liftTypedImpl :
    sha2CommonImpl vp ∘ₛ liftTypedImpl (ext := sha2RoleSpec vp) = sha2RoleImpl vp := by
  ext u : 1
  rcases u with n | t
  · rfl
  · simp [sha2CommonImpl, sha2RoleImpl, liftTypedImpl_apply]

/-- Lifting the role queries to the common interface, then evaluating over the roles, is the
identity. -/
theorem sha2CommonImpl_compose_liftRawImpl :
    sha2CommonImpl vp ∘ₛ liftRawImpl (hs := hashSpec (sha2Core vp)) =
      QueryImpl.id' (unifSpec + sha2RoleSpec vp) := by
  ext u : 1
  rcases u with n | j <;> simp [sha2CommonImpl, liftRawImpl_apply]

variable {optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y}
  {pkSeedDist : ProbComp (sha2Core vp).PkSeed}

variable (vp) in
/-- An adversary over the roles as an adversary on the common interface, against the experiment
of `romScheme` lifted to it. -/
@[expose] noncomputable def sha2CommonAdv
    (adv : UnforgeableAdversary (sha2RoleScheme vp optRand pkSeedDist)) :
    UnforgeableAdversary ((romScheme (sha2Core vp) (Equiv.refl _) optRand pkSeedDist).map
      (simulateQ' (liftTypedImpl (ext := sha2RoleSpec vp)))) :=
  adv.mapOracles liftRawImpl

/-- **The role world on the common interface.** The run of `sha2RoleScheme` against `adv` in the
random oracle model of the roles, from a cache, is the run under `sha2W1Impl` of the experiment
of `romScheme` lifted to the common interface against `sha2CommonAdv adv`. -/
theorem run_simulateQ_sha2W1Impl_eq
    (adv : UnforgeableAdversary (sha2RoleScheme vp optRand pkSeedDist))
    (c : (sha2RoleSpec vp).QueryCache) :
    (simulateQ (sha2RoleSpec vp).romImpl (unforgeableTranscriptExperiment adv)).run c =
      (simulateQ (sha2W1Impl vp)
        (unforgeableTranscriptExperiment (sha2CommonAdv vp adv))).run c := by
  have hnat := simulateQ_unforgeableTranscriptExperiment (sha2CommonImpl vp)
    (sigAlg := (romScheme (sha2Core vp) (Equiv.refl _) optRand pkSeedDist).map
      (simulateQ' (liftTypedImpl (ext := sha2RoleSpec vp)))) (sha2CommonAdv vp adv)
  have hid : adv.mapOracles (QueryImpl.id' (unifSpec + sha2RoleSpec vp))
      (sigAlg' := (romScheme (sha2Core vp) (Equiv.refl _) optRand pkSeedDist).map
        (simulateQ' (sha2RoleImpl vp))) = adv :=
    UnforgeableAdversary.mapOracles_id' adv
  rw [map_simulateQ'_map_simulateQ', sha2CommonAdv, UnforgeableAdversary.mapOracles_mapOracles,
    sha2CommonImpl_compose_liftRawImpl, sha2CommonImpl_compose_liftTypedImpl, hid] at hnat
  rw [sha2W1Impl, QueryImpl.simulateQ_compose]
  exact (congrArg (fun oa => (simulateQ (sha2RoleSpec vp).romImpl oa).run c) hnat).symm

end SLHDSA.Security
