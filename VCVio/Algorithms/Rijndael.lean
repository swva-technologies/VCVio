/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Hall
-/

module

public import Init

/-!
# Pure-Lean Rijndael block encryption

Executable, FFI-free forward Rijndael with a block of `4 · Nb` bytes and a key of `4 · Nk`
bytes, for `Nb, Nk ∈ {4, 6, 8}`. The shapes in use are AES-128, AES-192 and AES-256
(FIPS 197, `Nb = 4`) and Rijndael-256-256 (`Nb = Nk = 8`), which the SDitH signature scheme
uses for its 192- and 256-bit security levels.

The state is stored column-major: byte `4 c + r` is row `r` of column `c`, so a block is
read and written in order. The number of rounds is `max Nb Nk + 6`. Row `r` of ShiftRows
rotates left by `r` for `Nb ≤ 6` and by `0, 1, 3, 4` for `Nb = 8`. The key schedule applies
SubWord at word `i ≡ 4 (mod Nk)` when `Nk > 6`.

The S-box is computed from its definition (inversion in `GF(2⁸)`, then the affine map), not
transcribed. `expandKey` and `encryptWithSchedule` separate the key schedule from the rounds,
so a caller encrypting many blocks under one key computes the schedule once.

`ctrKeystream` is counter mode (NIST SP 800-38A, Section 6.5): the encryptions of the counter
blocks `iv + i`, read as big-endian integers modulo `2^(8 · blockBytes)` (the standard
incrementing function applied to the whole block). XOR with it encrypts and decrypts.

`ctrXorKeystream` is the variant whose counter blocks are `iv ⊕ i` (the counter XORed into the
whole block, big-endian), as MAYO's `AES-128-CTR(seed, iv, l)` derives its linear term. The two
agree while `iv + i` does not carry out of the bytes `i` occupies, in particular for a zero IV.

## References

- FIPS 197 (AES), Sections 5.1–5.2.
- NIST SP 800-38A, *Recommendation for Block Cipher Modes of Operation*, Section 6.5 and
  Appendix B.1 (counter mode).
- J. Daemen and V. Rijmen, *The Design of Rijndael*, 2nd ed., 2020, Section 3.4 and
  Appendix B.3 (other block and key lengths).
-/

public section

namespace VCVio.Algorithms.Rijndael

/-- A Rijndael shape: `nb` 32-bit columns in a block and `nk` 32-bit words in a key. -/
structure Shape where
  /-- Block length in 32-bit columns. -/
  nb : Nat
  /-- Key length in 32-bit words. -/
  nk : Nat
  deriving DecidableEq, Repr

namespace Shape

/-- AES-128: 16-byte blocks and keys. -/
@[expose] def aes128 : Shape := ⟨4, 4⟩

/-- AES-192: 16-byte blocks, 24-byte keys. -/
@[expose] def aes192 : Shape := ⟨4, 6⟩

/-- AES-256: 16-byte blocks, 32-byte keys. -/
@[expose] def aes256 : Shape := ⟨4, 8⟩

/-- Rijndael-256-256: 32-byte blocks and keys. -/
@[expose] def rijndael256 : Shape := ⟨8, 8⟩

/-- Block length in bytes. -/
@[expose] def blockBytes (s : Shape) : Nat := 4 * s.nb

/-- Key length in bytes. -/
@[expose] def keyBytes (s : Shape) : Nat := 4 * s.nk

/-- Number of rounds, `max Nb Nk + 6`. -/
@[expose] def rounds (s : Shape) : Nat := max s.nb s.nk + 6

/-- ShiftRows offset of row `r`: `r` for `Nb ≤ 6`, and `0, 1, 3, 4` for `Nb = 8`. -/
@[expose] def shiftOffset (s : Shape) (r : Nat) : Nat :=
  if s.nb = 8 then
    match r with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | _ => 4
  else r

end Shape

/-- Multiplication by `x` in `GF(2⁸) = GF(2)[x] / (x⁸ + x⁴ + x³ + x + 1)`. -/
@[expose] def xtime (b : UInt8) : UInt8 :=
  (b <<< 1) ^^^ (if b &&& 0x80 != 0 then 0x1b else 0)

/-- Multiplication in `GF(2⁸)`, by shift and add over the bits of `b`. -/
@[expose] def gmul (a b : UInt8) : UInt8 := Id.run do
  let mut acc : UInt8 := 0
  let mut x := a
  let mut y := b
  for _ in [0:8] do
    if y &&& 1 != 0 then acc := acc ^^^ x
    x := xtime x
    y := y >>> 1
  return acc

/-- The multiplicative inverse in `GF(2⁸)`, as `b ^ 254`, with `0 ↦ 0`. -/
@[expose] def ginv (b : UInt8) : UInt8 := Id.run do
  let mut acc : UInt8 := 1
  for _ in [0:254] do
    acc := gmul acc b
  return acc

/-- Left rotation of a byte by `k` bits, `0 < k < 8`. -/
@[expose] def rotl8 (b k : UInt8) : UInt8 := (b <<< k) ||| (b >>> (8 - k))

/-- The S-box entry of `b`: the inverse `s` of `b`, then the affine map
`s ⊕ (s ⋘ 1) ⊕ (s ⋘ 2) ⊕ (s ⋘ 3) ⊕ (s ⋘ 4) ⊕ 0x63`. -/
@[expose] def sboxEntry (b : UInt8) : UInt8 :=
  let s := ginv b
  s ^^^ rotl8 s 1 ^^^ rotl8 s 2 ^^^ rotl8 s 3 ^^^ rotl8 s 4 ^^^ 0x63

/-- The S-box, as a table of 256 bytes. -/
@[expose] def sbox : Array UInt8 := (Array.range 256).map fun i => sboxEntry i.toUInt8

/-- One S-box lookup. -/
@[expose] def sub (b : UInt8) : UInt8 := sbox[b.toNat]!

/-- The key schedule of shape `s`: the key (`4 Nk` bytes, missing bytes read as zero)
expanded to `Nb (Nr + 1)` words, stored as bytes. Round key `r` is bytes `4 Nb r` to
`4 Nb (r + 1) - 1`. -/
@[expose] def expandKey (s : Shape) (key : ByteArray) : Array UInt8 := Id.run do
  let nk := s.nk
  let total := s.nb * (s.rounds + 1)
  let mut w : Array UInt8 := (Array.range (4 * nk)).map fun i => key.get! i
  let mut rcon : UInt8 := 1
  for i in [nk:total] do
    let t0 := w[4 * (i - 1)]!
    let t1 := w[4 * (i - 1) + 1]!
    let t2 := w[4 * (i - 1) + 2]!
    let t3 := w[4 * (i - 1) + 3]!
    let (u0, u1, u2, u3) :=
      if i % nk == 0 then (sub t1 ^^^ rcon, sub t2, sub t3, sub t0)
      else if nk > 6 && i % nk == 4 then (sub t0, sub t1, sub t2, sub t3)
      else (t0, t1, t2, t3)
    if i % nk == 0 then rcon := xtime rcon
    w := w.push (w[4 * (i - nk)]! ^^^ u0)
    w := w.push (w[4 * (i - nk) + 1]! ^^^ u1)
    w := w.push (w[4 * (i - nk) + 2]! ^^^ u2)
    w := w.push (w[4 * (i - nk) + 3]! ^^^ u3)
  return w

/-- AddRoundKey: XOR round key `r` of the schedule `w` into the state. -/
@[expose] def addRoundKey (s : Shape) (w : Array UInt8) (r : Nat) (st : Array UInt8) :
    Array UInt8 :=
  (Array.range s.blockBytes).map fun i => st[i]! ^^^ w[s.blockBytes * r + i]!

/-- SubBytes: the S-box on every byte of the state. -/
@[expose] def subBytes (st : Array UInt8) : Array UInt8 := st.map sub

/-- ShiftRows: row `r` of the column-major state rotates left by `shiftOffset r`
columns. -/
@[expose] def shiftRows (s : Shape) (st : Array UInt8) : Array UInt8 :=
  (Array.range s.blockBytes).map fun i =>
    let r := i % 4
    let c := i / 4
    st[r + 4 * ((c + s.shiftOffset r) % s.nb)]!

/-- MixColumns: each column is multiplied by the circulant matrix `(2 3 1 1)` over
`GF(2⁸)`. -/
@[expose] def mixColumns (st : Array UInt8) : Array UInt8 :=
  (Array.range st.size).map fun i =>
    let c := 4 * (i / 4)
    let r := i % 4
    let a k := st[c + (r + k) % 4]!
    xtime (a 0) ^^^ (xtime (a 1) ^^^ a 1) ^^^ a 2 ^^^ a 3

/-- Encryption of one block under a precomputed key schedule `w = expandKey s key`:
`Nr - 1` full rounds, then a last round without MixColumns. Missing block bytes read as
zero; the output has `4 Nb` bytes. -/
@[expose] def encryptWithSchedule (s : Shape) (w : Array UInt8) (block : ByteArray) :
    ByteArray :=
  let nr := s.rounds
  let st₀ := addRoundKey s w 0 ((Array.range s.blockBytes).map fun i => block.get! i)
  let st := (List.range' 1 (nr - 1)).foldl
    (fun st r => addRoundKey s w r (mixColumns (shiftRows s (subBytes st)))) st₀
  ⟨addRoundKey s w nr (shiftRows s (subBytes st))⟩

/-- Encryption of one `4 Nb`-byte block under a `4 Nk`-byte key. -/
@[expose] def encryptBlock (s : Shape) (key block : ByteArray) : ByteArray :=
  encryptWithSchedule s (expandKey s key) block

/-- AES-128 encryption of a 16-byte block under a 16-byte key. -/
@[expose] def aes128Encrypt (key block : ByteArray) : ByteArray :=
  encryptBlock .aes128 key block

/-- AES-256 encryption of a 16-byte block under a 32-byte key. -/
@[expose] def aes256Encrypt (key block : ByteArray) : ByteArray :=
  encryptBlock .aes256 key block

/-- Rijndael-256-256 encryption of a 32-byte block under a 32-byte key. -/
@[expose] def rijndael256Encrypt (key block : ByteArray) : ByteArray :=
  encryptBlock .rijndael256 key block

/-- The ciphertext has the block length of the shape. -/
@[simp] theorem size_encryptWithSchedule (s : Shape) (w : Array UInt8) (block : ByteArray) :
    (encryptWithSchedule s w block).size = s.blockBytes := by
  simp [encryptWithSchedule, addRoundKey, ByteArray.size]

/-- `encryptBlock` returns a block of the shape's length. -/
@[simp] theorem size_encryptBlock (s : Shape) (key block : ByteArray) :
    (encryptBlock s key block).size = s.blockBytes :=
  size_encryptWithSchedule s _ block

/-- The `n`-byte big-endian encoding of `x mod 2^(8 n)`. -/
@[expose] def toBytesBE (n x : Nat) : ByteArray :=
  ⟨Array.ofFn (n := n) fun i => (x >>> (8 * (n - 1 - i.val))).toUInt8⟩

/-- A byte string read as a big-endian integer. -/
@[expose] def ofBytesBE (b : ByteArray) : Nat :=
  b.foldl (fun acc x => 256 * acc + x.toNat) 0

/-- Counter block `i` from the initial block `iv`: `iv + i` modulo `2^(8 · blockBytes)`,
big-endian. -/
@[expose] def counterBlock (s : Shape) (iv : ByteArray) (i : Nat) : ByteArray :=
  toBytesBE s.blockBytes (ofBytesBE iv + i)

/-- **Counter mode** (SP 800-38A, Section 6.5): the first `len` bytes of
`E(T₀) ‖ E(T₁) ‖ ⋯` with `Tᵢ = counterBlock s iv i`. -/
@[expose] def ctrKeystream (s : Shape) (key iv : ByteArray) (len : Nat) : ByteArray :=
  let w := expandKey s key
  let blocks := (len + s.blockBytes - 1) / s.blockBytes
  (Nat.fold blocks (fun i _ out => out ++ encryptWithSchedule s w (counterBlock s iv i))
    ByteArray.empty).extract 0 len

/-- The concatenated counter-block encryptions are `blocks · blockBytes` bytes long. -/
theorem size_fold_encrypt (s : Shape) (w : Array UInt8) (iv : ByteArray) (blocks : Nat) :
    (Nat.fold blocks (fun i _ out => out ++ encryptWithSchedule s w (counterBlock s iv i))
      ByteArray.empty).size = blocks * s.blockBytes := by
  induction blocks with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ, ByteArray.size_append, ih, size_encryptWithSchedule,
      Nat.succ_mul]

/-- The keystream has the requested length, for a shape with a nonempty block. -/
@[simp] theorem size_ctrKeystream (s : Shape) (key iv : ByteArray) (len : Nat)
    (hs : 0 < s.blockBytes) : (ctrKeystream s key iv len).size = len := by
  simp only [ctrKeystream, ByteArray.size_extract, size_fold_encrypt]
  have : len ≤ (len + s.blockBytes - 1) / s.blockBytes * s.blockBytes := by
    have h := Nat.div_add_mod (len + s.blockBytes - 1) s.blockBytes
    have h' := Nat.mod_lt (len + s.blockBytes - 1) hs
    rw [Nat.mul_comm] at h
    omega
  omega

/-- Counter block `i` from the initial block `iv`, XORed rather than added: `iv ⊕ i`, `i`
written big-endian over the block (bits of `i` beyond the block are dropped). -/
@[expose] def xorCounterBlock (s : Shape) (iv : ByteArray) (i : Nat) : ByteArray :=
  ⟨Array.ofFn (n := s.blockBytes) fun j =>
    iv[j.val]! ^^^ (i >>> (8 * (s.blockBytes - 1 - j.val))).toUInt8⟩

/-- **Counter mode with an XORed counter**: the first `len` bytes of `E(T₀) ‖ E(T₁) ‖ ⋯` with
`Tᵢ = xorCounterBlock s iv i`. -/
@[expose] def ctrXorKeystream (s : Shape) (key iv : ByteArray) (len : Nat) : ByteArray :=
  let w := expandKey s key
  let blocks := (len + s.blockBytes - 1) / s.blockBytes
  (Nat.fold blocks (fun i _ out => out ++ encryptWithSchedule s w (xorCounterBlock s iv i))
    ByteArray.empty).extract 0 len

/-- The concatenated XOR-counter block encryptions are `blocks · blockBytes` bytes long. -/
theorem size_fold_encrypt_xor (s : Shape) (w : Array UInt8) (iv : ByteArray) (blocks : Nat) :
    (Nat.fold blocks (fun i _ out => out ++ encryptWithSchedule s w (xorCounterBlock s iv i))
      ByteArray.empty).size = blocks * s.blockBytes := by
  induction blocks with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ, ByteArray.size_append, ih, size_encryptWithSchedule,
      Nat.succ_mul]

/-- The XOR-counter keystream has the requested length, for a shape with a nonempty block. -/
@[simp] theorem size_ctrXorKeystream (s : Shape) (key iv : ByteArray) (len : Nat)
    (hs : 0 < s.blockBytes) : (ctrXorKeystream s key iv len).size = len := by
  simp only [ctrXorKeystream, ByteArray.size_extract, size_fold_encrypt_xor]
  have : len ≤ (len + s.blockBytes - 1) / s.blockBytes * s.blockBytes := by
    have h := Nat.div_add_mod (len + s.blockBytes - 1) s.blockBytes
    have h' := Nat.mod_lt (len + s.blockBytes - 1) hs
    rw [Nat.mul_comm] at h
    omega
  omega

end VCVio.Algorithms.Rijndael
