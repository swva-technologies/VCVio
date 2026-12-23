/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.ByteModel

/-!
# SLH-DSA over SHA-256 and SHA-512 random oracles

FIPS 205 builds every hash function of its SHA-2 parameter sets from SHA-256 and SHA-512 at a
per-role byte layout (§11.2). This module states that model: SHA-256 and SHA-512 are random
oracles on byte strings, and SLH-DSA's internal algorithms evaluate every hash function by queries
of them at the role's layout, with `PRF_msg` an HMAC and `H_msg` an MGF1 mask of an inner hash.

## The oracle

`sha2Spec` is one random oracle on `Bool × List Byte` with `64`-byte answers. The tag selects the
function: `false` is SHA-256, which reads the first `32` bytes of the answer, and `true` is
SHA-512. Distinct tags are distinct inputs, so the two functions are independent random oracles;
an answer of SHA-256 carries `32` bytes that no evaluation reads, which an adversary against a
`32`-byte SHA-256 oracle ignores. The runtime `sha2Runtime` is VCVio's lazy random oracle
`ProbCompRuntime.rom sha2Spec` from the empty cache, the strong forging advantage is
`sha2StrongAdvantage`, the existential one `sha2Advantage`, and an adversary's budget is the
generic `RomQueryBound`, one count per query of either function.

Modelling the whole SHA-2 function as a random oracle hides its Merkle–Damgård structure: length
extension and collisions of the internal state are outside the model. The second is what the
category 5 attack on round-3 SPHINCS+ with SHA-256 used (Perlner, Kelsey and Cooper, 2022), and
the reason FIPS 205 uses SHA-512 for `H`, `T_ℓ`, `H_msg` and `PRF_msg` at categories 3 and 5.

## The scheme

`sha2HashImpl vp` evaluates a query of the three-oracle interface `hashSpec` of
`HashSig.SLHDSA.Security.Target` at its FIPS 205 §11.2 layout. With `w` the wide tag
(`sha2Wide`, SHA-512 at `n ≠ 16`):

* the tweakable hash: one query `PK.seed ‖ 0^(b - n) ‖ ADRSc ‖ M_1 ‖ … ‖ M_ℓ`, read at `n` bytes,
  of SHA-256 with `b = 64` for a single input block (`F`, `PRF`) and otherwise of the wide function
  with its block width `b` (`sha2ThashTag`, `sha2ThashString`);
* `H_msg`: the inner query `R ‖ PK.seed ‖ PK.root ‖ M` of the wide function, whose digest `d`
  (its `32` or `64` bytes, `sha2DigestLen`) seeds the MGF1 queries `R ‖ PK.seed ‖ d ‖ ctr` for
  `ctr < ⌈m / |d|⌉`, whose digests, concatenated, are read at `m` bytes;
* `PRF_msg`: HMAC of the wide function under `SK.prf`, zero-padded to the block width: the inner
  query `(K ⊕ ipad) ‖ opt_rand ‖ M` and the outer query `(K ⊕ opad) ‖ d`, read at `n` bytes.

`sha2RomScheme vp optRand pkSeedDist` is `romScheme` mapped through this evaluation.

## References

* NIST FIPS 205, §9 (Algorithms 18–20), §11.2 (SLH-DSA using SHA2).
* RFC 2104 (HMAC), RFC 8017 §B.2.1 (MGF1).
* R. Perlner, J. Kelsey, D. Cooper, *Breaking Category Five SPHINCS+ with SHA-256*, PQCrypto
  2022, <https://eprint.iacr.org/2022/1061>.
-/

public section

open OracleComp OracleSpec SignatureAlg MeasureTheory
open scoped ENNReal

namespace SLHDSA.Concrete

/-- **The FIPS SHA-2 bundle with `PRF` as a tweakable hash**: `sha2Primitives` with
`PRF(PK.seed, SK.seed, ADRS)` the tweakable hash of the single block `SK.seed` at the address key
of `ADRS`, the layout FIPS 205 §11.2.1 gives `PRF`. It differs from `sha2Primitives` only at
addresses outside the checked SHA-2 domain, where `sha2Primitives` returns the zero node. -/
@[expose] def sha2RomPrimitives (p : Params) : Primitives p :=
  { sha2Primitives p with
    PRF := fun pkSeed skSeed address => sha2Thash p pkSeed (sha2AdrsKey address) [skSeed] }

instance (p : Params) : SampleableType (sha2RomPrimitives p).PkSeed :=
  inferInstanceAs (SampleableType (Bytes p.n))
instance (p : Params) : SampleableType (sha2RomPrimitives p).SkSeed :=
  inferInstanceAs (SampleableType (Bytes p.n))
instance (p : Params) : SampleableType (sha2RomPrimitives p).SkPrf :=
  inferInstanceAs (SampleableType (Bytes p.n))
instance (p : Params) : SampleableType (sha2RomPrimitives p).Y :=
  inferInstanceAs (SampleableType (Bytes p.n))
instance (p : Params) : DecidableEq (sha2RomPrimitives p).Y :=
  inferInstanceAs (DecidableEq (Bytes p.n))

end SLHDSA.Concrete

namespace SLHDSA.Security

open Concrete

variable (vp : ValidatedParams)

/-- The SHA-2 primitive context at validated parameters `vp`: `PK.seed`, `SK.seed`, `SK.prf` and
nodes of `n` bytes, address keys the `22`-byte compressed `ADRSc`. -/
abbrev sha2Core : CorePrimitives vp.params := (sha2RomPrimitives vp.params).core

/-- An input of the SHA-2 oracle: the function (`false` SHA-256, `true` SHA-512) and the
message. -/
abbrev Sha2Input : Type := Bool × List Byte

/-- **The SHA-2 oracle**: SHA-256 and SHA-512 as one random oracle on tagged byte strings with
`64`-byte answers, SHA-256 reading the first `32`. -/
abbrev sha2Spec : OracleSpec Sha2Input := Sha2Input →ₒ Bytes 64

/-! ## Layouts -/

/-- The wide function of the parameter set: SHA-512 (`true`) at `n ≠ 16`, SHA-256 at `n = 16`. -/
@[expose] def sha2Wide : Bool := decide (vp.params.n ≠ 16)

/-- The digest length of a function: `64` bytes for SHA-512, `32` for SHA-256. -/
@[expose] def sha2DigestLen (w : Bool) : ℕ := if w then 64 else 32

/-- The block width of a function: `128` bytes for SHA-512, `64` for SHA-256. -/
@[expose] def sha2BlockLen (w : Bool) : ℕ := if w then 128 else 64

/-- The function of a tweakable-hash query with `k` input blocks: SHA-256 for one block (`F` and
`PRF`), the wide function otherwise. -/
@[expose] def sha2ThashTag (k : ℕ) : Bool := if k = 1 then false else sha2Wide vp

/-- The tweakable-hash layout `PK.seed ‖ 0^(b - n) ‖ ADRSc ‖ M_1 ‖ … ‖ M_ℓ`, `b` the block width of
its function. -/
@[expose] def sha2ThashString (pkSeed : Bytes vp.params.n) (adrsKey : Bytes 22)
    (xs : List (Bytes vp.params.n)) : List Byte :=
  pkSeed.toList ++ List.replicate (sha2BlockLen (sha2ThashTag vp xs.length) - vp.params.n) 0 ++
    adrsKey.toList ++ (xs.map Vector.toList).flatten

/-- The inner `H_msg` layout `R ‖ PK.seed ‖ PK.root ‖ M`. -/
@[expose] def sha2HmsgString (r pkSeed pkRoot : Bytes vp.params.n) (msg : List Byte) :
    List Byte :=
  r.toList ++ pkSeed.toList ++ pkRoot.toList ++ msg

/-- The four-byte big-endian counter of MGF1. -/
@[expose] def mgfCounter (ctr : ℕ) : List Byte :=
  (VCVio.Algorithms.Sha2.u32be ctr.toUInt32).data.toList

/-- The MGF1 layout `R ‖ PK.seed ‖ d ‖ ctr`. -/
@[expose] def sha2MgfString (r pkSeed : Bytes vp.params.n) (d : List Byte) (ctr : ℕ) :
    List Byte :=
  r.toList ++ pkSeed.toList ++ d ++ mgfCounter ctr

/-- The number of MGF1 blocks of `H_msg`: `⌈m / |d|⌉`. -/
@[expose] def sha2MgfBlocks : ℕ :=
  (vp.params.m + sha2DigestLen (sha2Wide vp) - 1) / sha2DigestLen (sha2Wide vp)

/-- The HMAC key `SK.prf ‖ 0^(b - n)`, zero-padded to the block width of the wide function. -/
@[expose] def sha2HmacKey (skPrf : Bytes vp.params.n) : List Byte :=
  skPrf.toList ++ List.replicate (sha2BlockLen (sha2Wide vp) - vp.params.n) 0

/-- The inner HMAC layout `(K ⊕ ipad) ‖ opt_rand ‖ M`. -/
@[expose] def sha2HmacInnerString (skPrf optRand : Bytes vp.params.n) (msg : List Byte) :
    List Byte :=
  (sha2HmacKey vp skPrf).map (· ^^^ 0x36) ++ optRand.toList ++ msg

/-- The outer HMAC layout `(K ⊕ opad) ‖ d`. -/
@[expose] def sha2HmacOuterString (skPrf : Bytes vp.params.n) (d : List Byte) : List Byte :=
  (sha2HmacKey vp skPrf).map (· ^^^ 0x5c) ++ d

/-! ## The scheme -/

/-- A query of the SHA-2 oracle as a program of the whole interface. -/
@[expose] noncomputable def sha2Query (x : Sha2Input) :
    OracleComp (unifSpec + sha2Spec) (Bytes 64) :=
  query (spec := sha2Spec) x

/-- The digest length of the wide function. -/
abbrev sha2Dl : ℕ := sha2DigestLen (sha2Wide vp)

/-- `H_msg` over the SHA-2 oracle: the inner query, read at its digest `d`, then the MGF1 queries
at `d`, their digests concatenated and read at `m` bytes. -/
@[expose] noncomputable def sha2HmsgProg (r pkSeed pkRoot : Bytes vp.params.n)
    (msg : List Byte) : OracleComp (unifSpec + sha2Spec) (Bytes vp.params.m) := do
  let d ← prefixBytes (sha2Dl vp) <$>
    sha2Query (sha2Wide vp, sha2HmsgString vp r pkSeed pkRoot msg)
  let bs ← (List.range (sha2MgfBlocks vp)).mapM fun ctr =>
    prefixBytes (sha2Dl vp) <$> sha2Query (sha2Wide vp, sha2MgfString vp r pkSeed d.toList ctr)
  pure (bytesOfList vp.params.m (bs.map Vector.toList).flatten)

/-- `PRF_msg` over the SHA-2 oracle: HMAC under `SK.prf`, the inner query read at its digest, the
outer at `n` bytes. -/
@[expose] noncomputable def sha2PrfMsgProg (skPrf optRand : Bytes vp.params.n)
    (msg : List Byte) : OracleComp (unifSpec + sha2Spec) (Bytes vp.params.n) := do
  let e ← prefixBytes (sha2Dl vp) <$>
    sha2Query (sha2Wide vp, sha2HmacInnerString vp skPrf optRand msg)
  prefixBytes vp.params.n <$> sha2Query (sha2Wide vp, sha2HmacOuterString vp skPrf e.toList)

/-- Each typed query evaluated over the SHA-2 oracle at its FIPS 205 §11.2 layout. -/
@[expose, simps] noncomputable def sha2HashImpl :
    QueryImpl (hashSpec (sha2Core vp)) (OracleComp (unifSpec + sha2Spec)) where
  toFun t :=
    match t with
    | .inl (.thash pkSeed adrsKey xs) =>
        (prefixBytes vp.params.n <$>
          sha2Query (sha2ThashTag vp xs.length, sha2ThashString vp pkSeed adrsKey xs) :
          OracleComp (unifSpec + sha2Spec) (Bytes vp.params.n))
    | .inl (.hmsg r pkSeed pkRoot msg) => sha2HmsgProg vp r pkSeed pkRoot msg
    | .inr q => sha2PrfMsgProg vp q.skPrf q.optRand q.msg

/-- The SHA-2 evaluation on the whole interface: uniform draws pass through, and every hash query
is `sha2HashImpl`. -/
@[expose] noncomputable def sha2Impl :
    QueryImpl (unifSpec + hashSpec (sha2Core vp)) (OracleComp (unifSpec + sha2Spec)) :=
  QueryImpl.ofLift unifSpec (OracleComp (unifSpec + sha2Spec)) + sha2HashImpl vp

/-- **SLH-DSA over SHA-256 and SHA-512 random oracles.** FIPS 205's internal key generation,
signing and verification, with every tweakable-hash, `PRF`, `PRF_msg` and `H_msg` evaluation
made of queries of the SHA-2 oracle at its §11.2 layout. The public seed is drawn from
`pkSeedDist` and `opt_rand` from `optRand`; the secret seeds are drawn uniformly. -/
@[expose] noncomputable def sha2RomScheme
    (optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y)
    (pkSeedDist : ProbComp (sha2Core vp).PkSeed) :
    SignatureAlg (OracleComp (unifSpec + sha2Spec)) (List Byte)
      (PublicKeyCore (sha2Core vp)) (SecretKeyCore (sha2Core vp))
      (GeneralScheme.SignatureCore vp (sha2Core vp)) :=
  (romScheme (sha2Core vp) (Equiv.refl _) optRand pkSeedDist).map (simulateQ' (sha2Impl vp))

/-- The runtime of the SHA-2 model: the lazy random oracle on tagged byte strings, from the empty
cache, with uniform draws as sampled. -/
noncomputable abbrev sha2Runtime : ProbCompRuntime (OracleComp (unifSpec + sha2Spec)) :=
  ProbCompRuntime.rom sha2Spec

/-- The forging advantage against `sha2RomScheme` under `sha2Runtime`. -/
noncomputable def sha2Advantage
    {optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y}
    {pkSeedDist : ProbComp (sha2Core vp).PkSeed}
    (adv : UnforgeableAdversary (sha2RomScheme vp optRand pkSeedDist)) : ℝ≥0∞ :=
  unforgeableAdvantage sha2Runtime adv

/-- The strong forging advantage against `sha2RomScheme` under `sha2Runtime`: the probability of
a valid pair of message and signature that the signing oracle never returned. -/
noncomputable def sha2StrongAdvantage
    {optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y}
    {pkSeedDist : ProbComp (sha2Core vp).PkSeed}
    (adv : StrongUnforgeableAdversary (sha2RomScheme vp optRand pkSeedDist)) : ℝ≥0∞ :=
  strongUnforgeableAdvantage sha2Runtime adv

variable {vp} in
/-- The strong forging advantage against `sha2RomScheme` is the strong unforgeability advantage
under `sha2Runtime`. -/
theorem sha2StrongAdvantage_def
    {optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y}
    {pkSeedDist : ProbComp (sha2Core vp).PkSeed}
    (adv : StrongUnforgeableAdversary (sha2RomScheme vp optRand pkSeedDist)) :
    sha2StrongAdvantage vp adv = strongUnforgeableAdvantage sha2Runtime adv := by
  rw [sha2StrongAdvantage]

variable {vp} in
/-- The forging advantage against `sha2RomScheme` is at most the strong forging advantage of the
same adversary program. -/
theorem sha2Advantage_le_sha2StrongAdvantage
    {optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y}
    {pkSeedDist : ProbComp (sha2Core vp).PkSeed}
    (adv : UnforgeableAdversary (sha2RomScheme vp optRand pkSeedDist)) :
    sha2Advantage vp adv ≤ sha2StrongAdvantage vp
      (⟨adv.main⟩ : StrongUnforgeableAdversary (sha2RomScheme vp optRand pkSeedDist)) :=
  unforgeableAdvantage_le_strongUnforgeableAdvantage _ adv

end SLHDSA.Security
