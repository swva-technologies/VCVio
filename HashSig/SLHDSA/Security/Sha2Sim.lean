/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Sub

/-!
# The simulated world of the SHA-2 roles

The simulated world answers the signer queries and the role queries from lazy random oracles,
`sha2ExtSpec`: the roles themselves, the part of each MGF1 block that `H_msg` keeps
(`sha2BlSpec`, keyed by the input of `H_msg` and the block), the rest of the block
(`sha2TlSpec`), and `PRF_msg` (`sha2PrSpec`). The signer reads `H_msg` from the parts and
`PRF_msg` from its oracle. A role query goes through the simulator `sha2SimRole`, which keeps the
answers it gave, the digests it gave at `H_msg` strings and the inner HMAC digests: an `hmsg`
string of the form `d ‖ ctr` with `d` a digest it gave answers the part and the rest of the block
of that input, and an `outer` string at an inner digest it gave answers `PRF_msg` of that input.

With `extra = true` the signer also queries the oracles at the role strings that the role world
would query for it, the digest string of `H_msg`, the rest of each block it reads and the inner
HMAC string, and discards the answers. These queries put in the simulated world every value the
role world holds.

## Main definitions

* `sha2ExtSpec`: the oracles of the simulated world.
* `sha2SimRole`: the simulator of the role queries.
* `sha2SimImpl`: the simulated world on the split interface, over the oracles.
* `sha2TImpl`: the simulated world as a handler with the oracles' cache in its state.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.Security

open Concrete

variable (vp : ValidatedParams)

/-! ## The oracles -/

/-- An MGF1 block of `H_msg`: its input and the block number. -/
abbrev Sha2BlkIdx := Sha2HmsgIn vp × ℕ

instance : DecidableEq (Sha2HmsgIn vp) :=
  inferInstanceAs (DecidableEq (Bytes vp.params.n × Bytes vp.params.n × Bytes vp.params.n ×
    List Byte))

instance : DecidableEq (Sha2BlkIdx vp) := inferInstanceAs (DecidableEq (Sha2HmsgIn vp × ℕ))

/-- The part of an MGF1 block that `H_msg` keeps. -/
abbrev sha2BlSpec : OracleSpec (Sha2BlkIdx vp) :=
  OracleSpec.ofFn fun i => Bytes (sha2SliceLen vp i.2)

/-- The rest of an MGF1 block. -/
abbrev sha2TlSpec : OracleSpec (Sha2BlkIdx vp) :=
  OracleSpec.ofFn fun i => Bytes (sha2Dl vp - sha2SliceLen vp i.2)

/-- `PRF_msg` as an oracle. -/
abbrev sha2PrSpec : OracleSpec (Sha2PrfIn vp) := OracleSpec.ofFn fun _ => Bytes vp.params.n

/-- **The oracles of the simulated world.** -/
abbrev sha2ExtSpec := sha2RoleSpec vp + (sha2BlSpec vp + (sha2TlSpec vp + sha2PrSpec vp))

instance : ∀ t, SampleableType ((sha2ExtSpec vp).Range t)
  | .inl j => inferInstanceAs (SampleableType ((sha2RoleSpec vp).Range j))
  | .inr (.inl i) => inferInstanceAs (SampleableType (Bytes (sha2SliceLen vp i.2)))
  | .inr (.inr (.inl i)) =>
      inferInstanceAs (SampleableType (Bytes (sha2Dl vp - sha2SliceLen vp i.2)))
  | .inr (.inr (.inr _)) => inferInstanceAs (SampleableType (Bytes vp.params.n))

/-- A query of a role oracle. -/
@[expose] noncomputable def extRole (j : Sha2Role vp) :
    OracleComp (unifSpec + sha2ExtSpec vp) ((sha2RoleSpec vp).Range j) :=
  query (spec := unifSpec + sha2ExtSpec vp) (.inr (.inl j))

/-- A query of a role oracle at an `hmsg` string. -/
@[expose] noncomputable def extHmsg (r s : Bytes vp.params.n) (rest : List Byte) :
    OracleComp (unifSpec + sha2ExtSpec vp) (Bytes (sha2Dl vp)) :=
  extRole vp (.hmsg r s rest)

/-- A query of a role oracle at an `inner` string. -/
@[expose] noncomputable def extInner (k o : Bytes vp.params.n) (msg : List Byte) :
    OracleComp (unifSpec + sha2ExtSpec vp) (Bytes (sha2Dl vp)) :=
  extRole vp (.inner k o msg)

/-- A query of a role oracle at an `outer` string. -/
@[expose] noncomputable def extOuter (k : Bytes vp.params.n) (e : Bytes (sha2Dl vp)) :
    OracleComp (unifSpec + sha2ExtSpec vp) (Bytes vp.params.n) :=
  extRole vp (.outer k e)

/-- A query of the part of an MGF1 block. -/
@[expose] noncomputable def extBl (i : Sha2BlkIdx vp) :
    OracleComp (unifSpec + sha2ExtSpec vp) (Bytes (sha2SliceLen vp i.2)) :=
  query (spec := unifSpec + sha2ExtSpec vp) (.inr (.inr (.inl i)))

/-- A query of the rest of an MGF1 block. -/
@[expose] noncomputable def extTl (i : Sha2BlkIdx vp) :
    OracleComp (unifSpec + sha2ExtSpec vp) (Bytes (sha2Dl vp - sha2SliceLen vp i.2)) :=
  query (spec := unifSpec + sha2ExtSpec vp) (.inr (.inr (.inr (.inl i))))

/-- A query of `PRF_msg`. -/
@[expose] noncomputable def extPr (y : Sha2PrfIn vp) :
    OracleComp (unifSpec + sha2ExtSpec vp) (Bytes vp.params.n) :=
  query (spec := unifSpec + sha2ExtSpec vp) (.inr (.inr (.inr (.inr y))))

/-! ## The simulator of the role queries -/

/-- The state of the simulator: the answers it gave at `hmsg` and `outer` strings, the input of
`H_msg` whose digest each `(R, PK.seed, d)` is, and the `(opt_rand, M)` whose inner HMAC digest
under a key each `e` is. -/
structure Sha2SimState where
  /-- The answers given at `hmsg` and `outer` strings. -/
  memo : (sha2RoleSpec vp).QueryCache
  /-- The input of `H_msg` whose digest under `(R, PK.seed)` is `d`. -/
  revH : Bytes vp.params.n × Bytes vp.params.n × Bytes (sha2Dl vp) → Option (Sha2HmsgIn vp)
  /-- The `(opt_rand, M)` whose inner HMAC digest under the key is `e`. -/
  revI : Bytes vp.params.n × Bytes (sha2Dl vp) → Option (Bytes vp.params.n × List Byte)

/-- The initial state of the simulator: nothing given. -/
@[expose] def Sha2SimState.init : Sha2SimState vp :=
  ⟨∅, fun _ => none, fun _ => none⟩

/-- The MGF1 block `d ‖ ctr_c` that a string after `R ‖ PK.seed` is, if any: the digest and a
block number below the block count. -/
@[expose] def sha2BlockParse (rest : List Byte) : Option (Bytes (sha2Dl vp) × ℕ) :=
  if rest.length = sha2Dl vp + 4 then
    ((List.range (sha2MgfBlocks vp)).find? fun c => rest.drop (sha2Dl vp) = mgfCounter c).map
      fun c => (bytesOfList (sha2Dl vp) rest, c)
  else none

/-- The input of `H_msg` whose digest string is `R ‖ PK.seed ‖ rest`. -/
@[expose] def sha2DigParse (r s : Bytes vp.params.n) (rest : List Byte) : Sha2HmsgIn vp :=
  (r, s, bytesOfList vp.params.n rest, rest.drop vp.params.n)

/-- An MGF1 block assembled from its part and its rest. -/
@[expose] def sha2BlkVal {c : ℕ} (a : Bytes (sha2SliceLen vp c))
    (b : Bytes (sha2Dl vp - sha2SliceLen vp c)) : Bytes (sha2Dl vp) :=
  bytesOfList (sha2Dl vp) (a.toList ++ b.toList)

/-- The block an `hmsg` string is, routed through the digests given: the input of `H_msg` and the
block number. -/
@[expose] def Sha2SimState.blockRoute (st : Sha2SimState vp) (r s : Bytes vp.params.n)
    (rest : List Byte) : Option (Sha2BlkIdx vp) :=
  (sha2BlockParse vp rest).bind fun p => (st.revH (r, s, p.1)).map fun x => (x, p.2)

/-- The answer at an `hmsg` string not answered before: the block it is routed to, else a fresh
digest, recorded as the digest of the input whose digest string it is. -/
@[expose] noncomputable def sha2SimHmsgFresh (r s : Bytes vp.params.n) (rest : List Byte) :
    StateT (Sha2SimState vp) (OracleComp (unifSpec + sha2ExtSpec vp)) (Bytes (sha2Dl vp)) := do
  let st ← get
  match Sha2SimState.blockRoute vp st r s rest with
  | some i => do
      let a ← liftM (extBl vp i)
      let b ← liftM (extTl vp i)
      pure (sha2BlkVal vp a b)
  | none => do
      let v ← liftM (extHmsg vp r s rest)
      if vp.params.n ≤ rest.length ∧ st.revH (r, s, v) = none then
        let revH' := Function.update st.revH (r, s, v) (some (sha2DigParse vp r s rest))
        set { st with revH := revH' }
      pure v

/-- The answer at an `outer` string not answered before: `PRF_msg` of the input whose inner
digest it holds, else a fresh value. -/
@[expose] noncomputable def sha2SimOuterFresh (k : Bytes vp.params.n) (e : Bytes (sha2Dl vp)) :
    StateT (Sha2SimState vp) (OracleComp (unifSpec + sha2ExtSpec vp)) (Bytes vp.params.n) := do
  let st ← get
  match st.revI (k, e) with
  | some p => liftM (extPr vp ⟨k, p.1, p.2⟩)
  | none => liftM (extOuter vp k e)

/-- **The simulator of the role queries.** -/
@[expose] noncomputable def sha2SimRole : (j : Sha2Role vp) →
    StateT (Sha2SimState vp) (OracleComp (unifSpec + sha2ExtSpec vp)) ((sha2RoleSpec vp).Range j)
  | .thash s k xs => liftM (extRole vp (.thash s k xs))
  | .other x => liftM (extRole vp (.other x))
  | .inner k o msg => do
      let e ← liftM (extInner vp k o msg)
      let st ← get
      if st.revI (k, e) = none then
        set { st with revI := Function.update st.revI (k, e) (some (o, msg)) }
      pure e
  | .outer k e => do
      let st ← get
      match st.memo (.outer k e) with
      | some v => pure v
      | none => do
          let v ← sha2SimOuterFresh vp k e
          modify fun st => { st with memo := st.memo.cacheQuery (.outer k e) v }
          pure v
  | .hmsg r s rest => do
      let st ← get
      match st.memo (.hmsg r s rest) with
      | some v => pure v
      | none => do
          let v ← sha2SimHmsgFresh vp r s rest
          modify fun st => { st with memo := st.memo.cacheQuery (.hmsg r s rest) v }
          pure v

/-! ## The signer -/

/-- The signer's answer to a signer query: the role oracle at `thash`, the part of the block at
`blk`, `PRF_msg` at `outer`. -/
@[expose] noncomputable def sha2SigBase : (q : Sha2SigQuery vp) →
    OracleComp (unifSpec + sha2ExtSpec vp) ((sha2SigSpec vp).Range q)
  | .thash s k xs => extRole vp (.thash s k xs)
  | .dig _ => pure ()
  | .blk x c _ => extBl vp (x, c)
  | .inner _ => pure ()
  | .outer y => extPr vp y

/-- The queries the signer adds with `extra = true`: the digest string of `H_msg` at `dig` and
`blk`, the rest of the block at `blk`, the inner HMAC string at `inner` and `outer`. -/
@[expose] noncomputable def sha2SigExtra : Sha2SigQuery vp →
    OracleComp (unifSpec + sha2ExtSpec vp) Unit
  | .thash .. => pure ()
  | .dig x => do let _ ← extRole vp (sha2DigRole vp x); pure ()
  | .blk x c _ => do
      let _ ← extRole vp (sha2DigRole vp x)
      let _ ← extTl vp (x, c)
      pure ()
  | .inner y => do let _ ← extInner vp y.skPrf y.optRand y.msg; pure ()
  | .outer y => do let _ ← extInner vp y.skPrf y.optRand y.msg; pure ()

/-- **The simulated world on the split interface, over the oracles.** -/
@[expose] noncomputable def sha2SimImpl (extra : Bool) :
    QueryImpl (sha2SubSpec vp) (StateT (Sha2SimState vp) (OracleComp (unifSpec + sha2ExtSpec vp)))
    where
  toFun
  | .inl n => liftM (query (spec := unifSpec + sha2ExtSpec vp) (.inl n) :
      OracleComp (unifSpec + sha2ExtSpec vp) (Fin (n + 1)))
  | .inr (.inl q) =>
      liftM ((if extra then sha2SigExtra vp q else pure ()) >>= fun _ => sha2SigBase vp q)
  | .inr (.inr j) => sha2SimRole vp j

/-- The simulator answers a uniform draw by the uniform draw. -/
theorem sha2SimImpl_apply_inl (extra : Bool) (n : ℕ) :
    sha2SimImpl vp extra (.inl n) = liftM (query (spec := unifSpec + sha2ExtSpec vp) (.inl n) :
      OracleComp (unifSpec + sha2ExtSpec vp) (Fin (n + 1))) := rfl

/-- **The simulated world** as a handler whose state holds the simulator's state and the cache of
the oracles. -/
@[expose] noncomputable def sha2TImpl (extra : Bool) :
    QueryImpl (sha2SubSpec vp)
      (StateT (Sha2SimState vp × (sha2ExtSpec vp).QueryCache) ProbComp) :=
  ((sha2ExtSpec vp).romImpl.mapStateTBase (sha2SimImpl vp extra)).flattenStateT

end SLHDSA.Security
