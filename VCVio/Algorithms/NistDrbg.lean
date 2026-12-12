/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Hall
-/

module

public import VCVio.Algorithms.Rijndael

/-!
# The NIST known-answer-test generator

The AES-256 counter-mode generator of the NIST post-quantum submission harness (rng.c,
shipped with every submission's PQCgenKAT_sign.c and PQCgenKAT_kem.c).
randombytes_init seeds it with 48 bytes of entropy and no personalization string, and
randombytes produces output. The harness runs one generator seeded with the bytes
`0, 1, …, 47` to draw each test's 48-byte seed and its message; most submissions then seed
a second generator with the test's seed for key generation and signing.

This is a pure, state-passing transcription: `update` is AES256_CTR_DRBG_Update, and
`randomBytes` returns the output together with the next state. Output is produced in whole
16-byte counter blocks, the last one truncated, followed by one `update`.

## References

- NIST SP 800-90A Rev. 1, Section 10.2.1 (CTR_DRBG without a derivation function), as
  specialised by the submission harness's rng.c.
-/

public section

namespace VCVio.Algorithms.NistDrbg

open VCVio.Algorithms.Rijndael

/-- The generator's state: a 32-byte AES-256 key and a 16-byte counter `V`. -/
structure State where
  /-- The AES-256 key. -/
  key : ByteArray
  /-- The counter block `V`. -/
  v : ByteArray

/-- Increment a counter block as a big-endian integer, wrapping at the top. -/
@[expose] def increment (v : ByteArray) : ByteArray := Id.run do
  let mut a := v.data
  let mut carry := true
  for k in [0:a.size] do
    let j := a.size - 1 - k
    if carry then
      let b := a[j]!
      a := a.set! j (b + 1)
      carry := b == 0xff
  return ⟨a⟩

/-- `n` successive counter blocks after `v`, encrypted under the AES-256 key schedule `w`,
and the last counter. The blocks are appended in order to one accumulator, so the output
is built in time linear in `n`. -/
@[expose] def counterBlocks (w : Array UInt8) (v : ByteArray) (n : Nat) :
    ByteArray × ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (16 * n)
  let mut v := v
  for _ in [0:n] do
    v := increment v
    out := out ++ encryptWithSchedule .aes256 w v
  return (out, v)

/-- AES256_CTR_DRBG_Update: three counter blocks, XOR-ed with the provided 48 bytes if
any, become the new key (first 32 bytes) and counter (last 16 bytes). -/
@[expose] def update (provided : Option ByteArray) (s : State) : State :=
  let temp := (counterBlocks (expandKey .aes256 s.key) s.v 3).1
  let temp := match provided with
    | some d => ByteArray.mk ((Array.range 48).map fun i => temp.get! i ^^^ d.get! i)
    | none => temp
  ⟨temp.extract 0 32, temp.extract 32 48⟩

/-- randombytes_init with 48 bytes of entropy and no personalization string. -/
@[expose] def init (entropy : ByteArray) : State :=
  update (some entropy) ⟨⟨Array.replicate 32 0⟩, ⟨Array.replicate 16 0⟩⟩

/-- randombytes: `n` output bytes, then the state after one `update` without provided
data. -/
@[expose] def randomBytes (s : State) (n : Nat) : ByteArray × State :=
  let (out, v) := counterBlocks (expandKey .aes256 s.key) s.v ((n + 15) / 16)
  (out.extract 0 n, update none ⟨s.key, v⟩)

end VCVio.Algorithms.NistDrbg
