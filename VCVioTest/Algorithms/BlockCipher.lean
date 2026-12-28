/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Hall
-/

module

public import VCVio.Algorithms.NistDrbg

/-!
# Block cipher and NIST generator regressions

Known answers for `VCVio.Algorithms.Rijndael` and `VCVio.Algorithms.NistDrbg`:

* AES-128, AES-192 and AES-256 against the example vectors of FIPS 197, Appendix C.1–C.3
  (key `00 01 …`, plaintext `00 11 22 … ff`);
* Rijndael-256-256 against the two vectors of *The Design of Rijndael* (2nd ed., 2020),
  Appendix B.3: the zero key encrypting the zero block, then encrypting that ciphertext;
* AES-128 counter mode against SP 800-38A, Appendix F.5.1 (the keystream is the ciphertext
  XOR the plaintext), the counter wrapping from `ff … ff` to `00 … 00`, and a keystream length
  that is not a multiple of the block;
* the NIST submission harness's generator, seeded with `0, 1, …, 47`, against the seeds and
  messages of the first two tests that every PQCgenKAT_sign file shares (a 48-byte seed,
  then a message of `33 (i + 1)` bytes).

Run `lake exe algorithm_tests`.
-/

public section

namespace VCVioTest.Algorithms.BlockCipher

open VCVio.Algorithms

def hexValue (c : Char) : UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c ∧ c ≤ 'F' then (c.toNat - 'A'.toNat + 10).toUInt8
  else 0

def parseHex (hex : String) : ByteArray := Id.run do
  let chars := hex.toList.toArray
  let mut out := ByteArray.empty
  for i in [0:chars.size / 2] do
    out := out.push (hexValue chars[2 * i]! <<< 4 ||| hexValue chars[2 * i + 1]!)
  return out

def ensure (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError s!"Block cipher check failed: {label}")

def checkHex (label : String) (actual : ByteArray) (expected : String) : IO Unit :=
  ensure label (actual == parseHex expected)

/-- The bytes `0, 1, …, n - 1`. -/
def counting (n : Nat) : ByteArray := ⟨(Array.range n).map (·.toUInt8)⟩

/-- The FIPS 197 Appendix C plaintext `00 11 22 … ff`. -/
def fipsPlaintext : ByteArray := ⟨(Array.range 16).map fun i => (17 * i).toUInt8⟩

/-- The ciphertext has the block length without opening the cipher. -/
example (key block : ByteArray) :
    (Rijndael.encryptBlock .rijndael256 key block).size = 32 := by
  simp [Rijndael.Shape.blockBytes, Rijndael.Shape.rijndael256]

def run : IO Unit := do
  checkHex "AES-128, FIPS 197 C.1" (Rijndael.aes128Encrypt (counting 16) fipsPlaintext)
    "69c4e0d86a7b0430d8cdb78070b4c55a"
  checkHex "AES-192, FIPS 197 C.2" (Rijndael.encryptBlock .aes192 (counting 24) fipsPlaintext)
    "dda97ca4864cdfe06eaf70a0ec0d7191"
  checkHex "AES-256, FIPS 197 C.3" (Rijndael.aes256Encrypt (counting 32) fipsPlaintext)
    "8ea2b7ca516745bfeafc49904b496089"
  let zero : ByteArray := ⟨Array.replicate 32 0⟩
  let c₀ := Rijndael.rijndael256Encrypt zero zero
  checkHex "Rijndael-256-256, Design of Rijndael B.3, zero block" c₀
    "c6227e7740b7e53b5cb77865278eab0726f62366d9aabad908936123a1fc8af3"
  checkHex "Rijndael-256-256, Design of Rijndael B.3, second block"
    (Rijndael.rijndael256Encrypt zero c₀)
    "9843e807319c32ad1ea3935ef56a2ba96e4bf19c30e47d88a2b97cbbf2e159e7"
  let sp := parseHex "2b7e151628aed2a6abf7158809cf4f3c"
  let spIv := parseHex "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff"
  checkHex "AES-128-CTR, SP 800-38A F.5.1 keystream" (Rijndael.ctrKeystream .aes128 sp spIv 64)
    "ec8cdf7398607cb0f2d21675ea9ea1e4362b7c3c6773516318a077d7fc5073ae\
      6a2cc3787889374fbeb4c81b17ba6c44e89c399ff0f198c6d40a31db156cabfe"
  checkHex "AES-128-CTR, counter wrap"
    (Rijndael.ctrKeystream .aes128 (counting 16) ⟨Array.replicate 16 0xff⟩ 48)
    "3c441f32ce07822364d7a2990e50bb13c6a13b37878f5b826f4f8162a1c8d879\
      7346139595c0b41e497bbde365f42d0a"
  checkHex "AES-128-CTR, partial last block"
    (Rijndael.ctrKeystream .aes128 (counting 16) ⟨Array.replicate 16 0⟩ 40)
    "c6a13b37878f5b826f4f8162a1c8d8797346139595c0b41e497bbde365f42d0a49d68753999ba68c"
  checkHex "AES-128-CTR with an XORed counter, SP 800-38A F.5.1 key and IV"
    (Rijndael.ctrXorKeystream .aes128 sp spIv 64)
    "ec8cdf7398607cb0f2d21675ea9ea1e4688412675f6fc11e39c4ed0a2aa11d08\
      6872c0b36f62ba7634b8eb9550babf3e80d33eeafaac94c61cd445507a15f70c"
  checkHex "AES-128-CTR with an XORed counter, all-ones IV, partial last block"
    (Rijndael.ctrXorKeystream .aes128 (counting 16) ⟨Array.replicate 16 0xff⟩ 40)
    "3c441f32ce07822364d7a2990e50bb13b6b5c2d82d8bd40fcf4ed8f4ae6e97ee76414946ae401144"
  checkHex "AES-128-CTR with an XORed counter, zero IV: the added counter's keystream"
    (Rijndael.ctrXorKeystream .aes128 (counting 16) ⟨Array.replicate 16 0⟩ 40)
    "c6a13b37878f5b826f4f8162a1c8d8797346139595c0b41e497bbde365f42d0a49d68753999ba68c"
  let s := NistDrbg.init (counting 48)
  let (seed₀, s) := NistDrbg.randomBytes s 48
  let (msg₀, s) := NistDrbg.randomBytes s 33
  let (seed₁, s) := NistDrbg.randomBytes s 48
  let (msg₁, _) := NistDrbg.randomBytes s 66
  checkHex "NIST harness generator, seed 0" seed₀
    "061550234D158C5EC95595FE04EF7A25767F2E24CC2BC479D09D86DC9ABCFDE7\
      056A8C266F9EF97ED08541DBD2E1FFA1"
  checkHex "NIST harness generator, message 0" msg₀
    "D81C4D8D734FCBFBEADE3D3F8A039FAA2A2C9957E835AD55B22E75BF57BB556AC8"
  checkHex "NIST harness generator, seed 1" seed₁
    "64335BF29E5DE62842C941766BA129B0643B5E7121CA26CFC190EC7DC3543830\
      557FDD5C03CF123A456D48EFEA43C868"
  checkHex "NIST harness generator, message 1" msg₁
    "225D5CE2CEAC61930A07503FB59F7C2F936A3E075481DA3CA299A80F8C5DF922\
      3A073E7B90E02EBF98CA2227EBA38C1AB2568209E46DBA961869C6F83983B17DCD49"
  IO.println "Shared block cipher tests: PASS"

end VCVioTest.Algorithms.BlockCipher
