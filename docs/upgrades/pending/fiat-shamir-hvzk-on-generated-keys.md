# Fiat-Shamir HVZK on generated keys

The Fiat-Shamir CMA-to-NMA chain assumes HVZK only on the support of the key generator,
`σ.HVZKOn hr.supportRel simT ζ_zk`, instead of `σ.HVZK simT ζ_zk` on all of `rel`. The reachable
keypair invariant `CmaData.Valid` is now used at `rel := hr.supportRel`.

## Changed hypotheses

These take `hHVZK : σ.HVZKOn hr.supportRel simT ζ_zk`:

- `FiatShamir.cma_to_nma_advantage_bound`
- `FiatShamir.unforgeableAdvantage_le_cmaSim_add` (the Schnorr AGM simulation bound in
  `VCVio/Schemes/Schnorr/AGM/Simulation.lean` migrates as below)
- `FiatShamir.Stateful.signedFreshAdv_H3_bound` and the other `Stateful.Chain.Reduction`
  theorems that took `σ.HVZK`
- `FiatShamir.Stateful.cmaReal_cmaSim_measureETVDist_sign_le_cmaSignEpsCore_of_valid`,
  `cmaH3StepFacts_of_hvzk_predictability` and the other `Stateful.Hops` theorems that took
  `σ.HVZK`

A caller with `h : σ.HVZK simT ζ_zk` passes `h.hvzkOn fun _ _ => hr.rel_of_supportRel`.

`FiatShamir.Stateful.CmaH3StepFacts` and the `Stateful.Hops` theorems with a `hvalid` argument use
`CmaData.Valid (rel := hr.supportRel)`. Prove it for a generated keypair with
`(hr.supportRel_eq_true_iff pk sk).mpr hmem`.

## Unchanged

`FiatShamir.euf_cma_to_nma`, `FiatShamir.euf_cma_bound` and `FiatShamir.perfectlyCorrect` keep
their statements. The generalized forms are `euf_cma_to_nma_of_hvzkOn`,
`euf_cma_bound_of_hvzkOn` and `perfectlyCorrect_of_perfectlyCompleteOn`.
