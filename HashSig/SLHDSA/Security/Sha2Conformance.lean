/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Model
public import HashSig.SLHDSA.Security.ByteConformance

/-!
# The SHA-2 oracle model answered by SHA-256 and SHA-512

`sha2RomScheme` evaluates every SLH-DSA hash function by queries of one oracle on tagged byte
strings. This module answers that oracle by SHA-256 (tag `false`) and SHA-512 (tag `true`), zero
padded to `64` bytes, and proves that the result is FIPS 205's SHA-2 internal algorithms.

## Main definitions

* `sha2Hash`: SHA-256 or SHA-512, chosen by the tag.
* `sha2Answer`: the oracle answered by `sha2Hash`.
* `Concrete.sha2RomPrimitives`: the FIPS SHA-2 bundle with `PRF` read as the tweakable hash at a
  singleton block. It agrees with `sha2Primitives` at every address of the checked SHA-2 domain
  (`Concrete.sha2RomPrimitives_PRF_eq_of_ofAdrs_eq_ok`), which contains every address that the
  FIPS 205 algorithms derive; off that domain `sha2Primitives` returns the zero node.

## Main results

* `SLHDSA.Security.unifFwdAnswerImpl_sha2Answer_compose_sha2Impl`: each hash query evaluated
  over the SHA-2 oracle, with the oracle answered by `sha2Answer`, is the FIPS 205 SHA-2 hash
  function.
* `SLHDSA.Security.sha2RomScheme_map_sha2Answer`: `sha2RomScheme` answered by `sha2Answer` is
  `internalAlg` of `sha2RomPrimitives`.

The MGF1 and HMAC lemmas over byte arrays (`VCVio.Algorithms.Sha2.mgf1_toList`,
`VCVio.Algorithms.Sha2.hmacKey0_toList`, `VCVio.Algorithms.Sha2.xorConst_toList`) read those
constructions as lists.
-/

public section

open OracleComp OracleSpec

namespace VCVio.Algorithms.Sha2

/-- Pushing the images of a list onto a byte array appends them. -/
theorem foldl_push_toList {α : Type} (f : α → UInt8) (l : List α) (b : ByteArray) :
    (l.foldl (fun b a => b.push (f a)) b).data.toList = b.data.toList ++ l.map f := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih]; simp [ByteArray.push]

/-- The HMAC-SHA-256 key block of a key of at most `64` bytes: the key padded with zeros to `64`
bytes. -/
theorem hmacKey0_toList (key : ByteArray) (h : key.size ≤ 64) :
    (hmacKey0 key).data.toList = key.data.toList ++ List.replicate (64 - key.size) 0 := by
  unfold hmacKey0
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [show ¬ key.size > 64 by omega, ite_false]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  change (List.foldl (fun b a => b.push ((fun _ => (0 : UInt8)) a)) key
    (List.range' 0 (64 - key.size))).data.toList = _
  rw [foldl_push_toList]
  simp

/-- The HMAC-SHA-512 key block of a key of at most `128` bytes: the key padded with zeros to
`128` bytes. -/
theorem hmacKey0Sha512_toList (key : ByteArray) (h : key.size ≤ 128) :
    (hmacKey0Sha512 key).data.toList = key.data.toList ++ List.replicate (128 - key.size) 0 := by
  unfold hmacKey0Sha512
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [show ¬ key.size > 128 by omega, ite_false]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  change (List.foldl (fun b a => b.push ((fun _ => (0 : UInt8)) a)) key
    (List.range' 0 (128 - key.size))).data.toList = _
  rw [foldl_push_toList]
  simp

/-- XOR with a constant byte, byte by byte. -/
theorem xorConst_toList (b : ByteArray) (c : UInt8) :
    (xorConst b c).data.toList = b.data.toList.map (· ^^^ c) := by
  unfold xorConst
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  change (List.foldl (fun b_1 a => b_1.push ((fun a => b[a]! ^^^ c) a)) ByteArray.empty
    (List.range' 0 b.size)).data.toList = _
  rw [foldl_push_toList]
  apply List.ext_getElem
  · simp
  intro i h1 h2
  simp only [ByteArray.data_empty, Array.toList_empty, List.nil_append, List.getElem_map,
    List.getElem_range', one_mul, zero_add, Array.getElem_toList, UInt8.xor_left_inj]
  have hi : i < b.size := by simpa using h2
  rw [getElem!_pos b i hi]
  rfl

/-- Appending the byte arrays of a list concatenates their bytes. -/
theorem foldl_append_toList {α : Type} (g : α → ByteArray) (l : List α) (b : ByteArray) :
    (l.foldl (fun b a => b ++ g a) b).data.toList =
      b.data.toList ++ l.flatMap fun a => (g a).data.toList := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, ByteArray.data_append, _root_.Array.toList_append, List.flatMap_cons,
      List.append_assoc]

/-- MGF1-SHA-256 is the prefix of `L` bytes of the hashes of the seed and a counter. -/
theorem mgf1_toList (seed : ByteArray) (L : ℕ) :
    (mgf1 seed L).data.toList = ((List.range' 0 ((L + 31) / 32)).flatMap fun c =>
      (sha256 (seed ++ u32be c.toUInt32)).data.toList).take L := by
  unfold mgf1
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  change ((List.foldl (fun b a => b ++ (fun c => sha256 (seed ++ u32be c.toUInt32)) a)
    ByteArray.empty (List.range' 0 ((L + 31) / 32))).extract 0 L).data.toList = _
  rw [ByteArray.data_extract, _root_.Array.toList_extract, foldl_append_toList]
  simp

/-- MGF1-SHA-512 is the prefix of `L` bytes of the hashes of the seed and a counter. -/
theorem mgf1Sha512_toList (seed : ByteArray) (L : ℕ) :
    (mgf1Sha512 seed L).data.toList = ((List.range' 0 ((L + 63) / 64)).flatMap fun c =>
      (sha512 (seed ++ u32be c.toUInt32)).data.toList).take L := by
  unfold mgf1Sha512
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  change ((List.foldl (fun b a => b ++ (fun c => sha512 (seed ++ u32be c.toUInt32)) a)
    ByteArray.empty (List.range' 0 ((L + 63) / 64))).extract 0 L).data.toList = _
  rw [ByteArray.data_extract, _root_.Array.toList_extract, foldl_append_toList]
  simp

end VCVio.Algorithms.Sha2

namespace SLHDSA.Concrete

/-- `sha2RomPrimitives` and `sha2Primitives` have the same `PRF` at every address of the checked
SHA-2 domain. -/
theorem sha2RomPrimitives_PRF_eq_of_ofAdrs_eq_ok {p : Params} {a : Adrs} {checked : Sha2Address}
    (h : Sha2Address.ofAdrs a = .ok checked) (pkSeed skSeed : Bytes p.n) :
    (sha2RomPrimitives p).PRF pkSeed skSeed a = (sha2Primitives p).PRF pkSeed skSeed a := by
  have hval : checked.value = a := by
    unfold Sha2Address.ofAdrs at h
    split_ifs at h
    cases h
    rfl
  have hkey : sha2AdrsKey a = checked.bytes := by
    rw [← hval]
    exact sha2AdrsKey_eq_of_compressSha2Checked_eq_ok (Sha2Address.compressSha2Checked_eq checked)
  have hcat : concatBytes [skSeed] = bytesToByteArray skSeed := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [concatBytes]
  change sha2Thash p pkSeed (sha2AdrsKey a) [skSeed] =
    checkedNodeOrZero (sha2PRFChecked pkSeed skSeed a)
  rw [sha2PRFChecked, h, hkey]
  simp only [sha2Thash, List.length_singleton, ite_true, hcat, byteArrayPrefixOrZero,
    checkedNodeOrZero, sha2Prefix256]
  rfl

end SLHDSA.Concrete

namespace SLHDSA.Security

open Concrete VCVio.Algorithms.Sha2

/-- SHA-256 (`false`) or SHA-512 (`true`). -/
@[expose] def sha2Hash (w : Bool) (x : ByteArray) : ByteArray := if w then sha512 x else sha256 x

/-- The output of `sha2Hash w` has the digest length of `w`. -/
@[simp] theorem size_sha2Hash (w : Bool) (x : ByteArray) :
    (sha2Hash w x).size = sha2DigestLen w := by
  cases w <;> simp [sha2Hash, sha2DigestLen]

/-- **SHA-256 and SHA-512 as the SHA-2 oracle**: the answer at `(w, x)` is `sha2Hash w x`,
followed by zeros to `64` bytes. -/
@[expose, simps -isSimp] def sha2Answer : QueryImpl sha2Spec Id where
  toFun x := bytesOfList 64 (sha2Hash x.1 x.2.toByteArray).data.toList

/-- The first `j` bytes of `bytesOfList k l`, for a list `l` of `j ≤ k` bytes, are `l`. -/
theorem take_toList_bytesOfList {k j : ℕ} {l : List Byte} (hj : j ≤ k) (hl : l.length = j) :
    (bytesOfList k l).toList.take j = l := by
  apply List.ext_getElem
  · simp; omega
  · intro i h₁ h₂
    simp [bytesOfList, List.getD_eq_getElem?_getD, h₂]

/-- The digest of an answer of `sha2Answer` is the hash. -/
theorem toList_prefixBytes_digest_sha2Answer (w : Bool) (x : List Byte) :
    (prefixBytes (sha2DigestLen w) (sha2Answer (w, x))).toList =
      (sha2Hash w x.toByteArray).data.toList := by
  have hdl : sha2DigestLen w ≤ 64 := by cases w <;> simp [sha2DigestLen]
  rw [toList_prefixBytes_of_le hdl, sha2Answer_apply]
  exact take_toList_bytesOfList hdl (by simp)

/-- The first `k` bytes of an answer of `sha2Answer`, `k` at most the digest length, are the first
`k` bytes of the hash. -/
theorem toList_prefixBytes_sha2Answer {k : ℕ} (w : Bool) (x : List Byte)
    (hk : k ≤ sha2DigestLen w) :
    (prefixBytes k (sha2Answer (w, x))).toList =
      (sha2Hash w x.toByteArray).data.toList.take k := by
  have hdl : sha2DigestLen w ≤ 64 := by cases w <;> simp [sha2DigestLen]
  rw [← toList_prefixBytes_digest_sha2Answer, toList_prefixBytes_of_le (by omega),
    toList_prefixBytes_of_le hdl, List.take_take, Nat.min_eq_left hk]

/-- A fixed-width read of `k` bytes of a hash, `k` at most its digest length. -/
theorem toList_byteArrayPrefixOrZero_sha2Hash {k : ℕ} (w : Bool) (x : ByteArray)
    (hk : k ≤ sha2DigestLen w) :
    (byteArrayPrefixOrZero (sha2Hash w x) k).toList = (sha2Hash w x).data.toList.take k :=
  toList_byteArrayPrefixOrZero_of_le (by simpa using hk)

variable {vp : ValidatedParams}

/-! ## The oracle at each layout -/

/-- The tweakable-hash layout as a byte array. -/
theorem toByteArray_sha2ThashString (pkSeed : Bytes vp.params.n) (adrsKey : Bytes 22)
    (xs : List (Bytes vp.params.n)) :
    (sha2ThashString vp pkSeed adrsKey xs).toByteArray =
      bytesToByteArray pkSeed ++
        zeroByteArray (sha2BlockLen (sha2ThashTag vp xs.length) - vp.params.n) ++
        bytesToByteArray adrsKey ++ concatBytes xs := by
  apply toByteArray_eq_of_toList_data_eq
  simp [ByteArray.data_append, zeroByteArray, sha2ThashString]

/-- FIPS 205's SHA-2 tweakable hash is a fixed-width read of `sha2Hash` at the tweakable-hash
layout. -/
theorem sha2Thash_eq_sha2Hash (pkSeed : Bytes vp.params.n) (adrsKey : Bytes 22)
    (xs : List (Bytes vp.params.n)) :
    sha2Thash vp.params pkSeed adrsKey xs =
      byteArrayPrefixOrZero (sha2Hash (sha2ThashTag vp xs.length)
        (sha2ThashString vp pkSeed adrsKey xs).toByteArray) vp.params.n := by
  rw [toByteArray_sha2ThashString, sha2Thash]
  by_cases h1 : xs.length = 1
  · simp [h1, sha2ThashTag, sha2BlockLen, sha2Hash, sha2Prefix256Key]
  · by_cases h16 : vp.params.n = 16
    · simp [h1, h16, sha2ThashTag, sha2Wide, sha2BlockLen, sha2Hash, sha2Prefix256Key]
    · simp [h1, h16, sha2ThashTag, sha2Wide, sha2BlockLen, sha2Hash, sha2Prefix512Key]

/-- The oracle at the tweakable-hash layout, read at `n ≤ 32` bytes, is FIPS 205's SHA-2 tweakable
hash. -/
theorem prefixBytes_sha2Answer_thash (hn : vp.params.n ≤ 32) (pkSeed : Bytes vp.params.n)
    (adrsKey : Bytes 22) (xs : List (Bytes vp.params.n)) :
    prefixBytes vp.params.n
        (sha2Answer (sha2ThashTag vp xs.length, sha2ThashString vp pkSeed adrsKey xs)) =
      sha2Thash vp.params pkSeed adrsKey xs := by
  have hk : vp.params.n ≤ sha2DigestLen (sha2ThashTag vp xs.length) := by
    cases sha2ThashTag vp xs.length <;> simp [sha2DigestLen] <;> omega
  apply Vector.toList_inj.mp
  rw [toList_prefixBytes_sha2Answer _ _ hk, sha2Thash_eq_sha2Hash,
    toList_byteArrayPrefixOrZero_sha2Hash _ _ hk]

/-- MGF1 over `sha2Hash w`, as a list: the first `L` bytes of the hashes of the seed and each
counter below `⌈L / |d|⌉`. -/
theorem toList_mgf1_sha2Hash (w : Bool) (seed : ByteArray) (L : ℕ) :
    (if w then mgf1Sha512 seed L else mgf1Sha256 seed L).data.toList =
      ((List.range' 0 ((L + sha2DigestLen w - 1) / sha2DigestLen w)).flatMap fun c =>
        (sha2Hash w (seed ++ u32be c.toUInt32)).data.toList).take L := by
  cases w
  · simp [mgf1Sha256, mgf1_toList, sha2Hash, sha2DigestLen]
  · simp [mgf1Sha512_toList, sha2Hash, sha2DigestLen]

/-- The hashes of the counters below `B` have `B` digest lengths of bytes. -/
theorem length_flatMap_sha2Hash (w : Bool) (seed : ByteArray) (B : ℕ) :
    ((List.range' 0 B).flatMap fun c =>
      (sha2Hash w (seed ++ u32be c.toUInt32)).data.toList).length = B * sha2DigestLen w := by
  simp [List.length_flatMap]

/-- FIPS 205's SHA-2 `H_msg`, as a list: MGF1 over the wide function at the seed
`R ‖ PK.seed ‖ d`, `d` the wide hash of `R ‖ PK.seed ‖ PK.root ‖ M`. -/
theorem toList_sha2Hmsg (r pkSeed pkRoot : Bytes vp.params.n) (msg : List Byte) :
    (sha2Hmsg vp.params r pkSeed pkRoot msg).toList =
      ((List.range' 0 (sha2MgfBlocks vp)).flatMap fun c =>
        (sha2Hash (sha2Wide vp) (bytesToByteArray r ++ bytesToByteArray pkSeed ++
          sha2Hash (sha2Wide vp) (sha2HmsgString vp r pkSeed pkRoot msg).toByteArray ++
          u32be c.toUInt32)).data.toList).take vp.params.m := by
  have hin : (sha2HmsgString vp r pkSeed pkRoot msg).toByteArray =
      bytesToByteArray r ++ bytesToByteArray pkSeed ++ bytesToByteArray pkRoot ++
        ByteArray.mk msg.toArray := by
    apply toByteArray_eq_of_toList_data_eq
    simp [ByteArray.data_append, sha2HmsgString]
  have key : ∀ w : Bool, w = sha2Wide vp →
      (sha2Hmsg vp.params r pkSeed pkRoot msg).toList =
        (byteArrayPrefixOrZero (if w then mgf1Sha512 (bytesToByteArray r ++
          bytesToByteArray pkSeed ++ sha2Hash w (sha2HmsgString vp r pkSeed pkRoot msg).toByteArray)
            vp.params.m else mgf1Sha256 (bytesToByteArray r ++ bytesToByteArray pkSeed ++
          sha2Hash w (sha2HmsgString vp r pkSeed pkRoot msg).toByteArray) vp.params.m)
          vp.params.m).toList := by
    intro w hw
    rw [sha2Hmsg, hin]
    by_cases h16 : vp.params.n = 16
    · subst hw; simp [h16, sha2Wide, sha2Hash]
    · subst hw; simp [h16, sha2Wide, sha2Hash]
  rw [key _ rfl]
  set seed := bytesToByteArray r ++ bytesToByteArray pkSeed ++
    sha2Hash (sha2Wide vp) (sha2HmsgString vp r pkSeed pkRoot msg).toByteArray
  have hlist := toList_mgf1_sha2Hash (sha2Wide vp) seed vp.params.m
  have hlen : vp.params.m ≤ (if sha2Wide vp then mgf1Sha512 seed vp.params.m
      else mgf1Sha256 seed vp.params.m).size := by
    rw [← ByteArray.size_data, ← Array.length_toList, hlist, List.length_take,
      length_flatMap_sha2Hash]
    have hd : 0 < sha2DigestLen (sha2Wide vp) := by
      cases sha2Wide vp <;> simp [sha2DigestLen]
    have := Nat.lt_mul_div_succ (vp.params.m + sha2DigestLen (sha2Wide vp) - 1) hd
    have h2 : vp.params.m ≤ (vp.params.m + sha2DigestLen (sha2Wide vp) - 1) /
        sha2DigestLen (sha2Wide vp) * sha2DigestLen (sha2Wide vp) := by
      have := Nat.div_add_mod (vp.params.m + sha2DigestLen (sha2Wide vp) - 1)
        (sha2DigestLen (sha2Wide vp))
      have := Nat.mod_lt (vp.params.m + sha2DigestLen (sha2Wide vp) - 1) hd
      rw [Nat.mul_comm]
      omega
    omega
  rw [toList_byteArrayPrefixOrZero_of_le hlen, hlist, List.take_take, Nat.min_self]
  rfl

/-- FIPS 205's SHA-2 `PRF_msg`, as a list: the first `n` bytes of the HMAC over the wide
function. -/
theorem toList_sha2PRFmsg (hn : vp.params.n ≤ 32) (skPrf optRand : Bytes vp.params.n)
    (msg : List Byte) :
    (sha2PRFmsg skPrf optRand msg).toList =
      (sha2Hash (sha2Wide vp) (sha2HmacOuterString vp skPrf
        (sha2Hash (sha2Wide vp)
          (sha2HmacInnerString vp skPrf optRand msg).toByteArray).data.toList).toByteArray
        ).data.toList.take vp.params.n := by
  have hsz : (bytesToByteArray skPrf).size = vp.params.n := by
    simp [bytesToByteArray, ByteArray.size]
  have hk : vp.params.n ≤ sha2DigestLen (sha2Wide vp) := by
    cases sha2Wide vp <;> simp [sha2DigestLen] <;> omega
  rw [sha2PRFmsg]
  by_cases h16 : vp.params.n = 16
  · have hw : sha2Wide vp = false := by simp [sha2Wide, h16]
    have hkey : (hmacKey0 (bytesToByteArray skPrf)).data.toList = sha2HmacKey vp skPrf := by
      rw [hmacKey0_toList _ (by omega), hsz]
      simp [sha2HmacKey, hw, sha2BlockLen]
    have hin : (sha2HmacInnerString vp skPrf optRand msg).toByteArray =
        xorConst (hmacKey0 (bytesToByteArray skPrf)) 0x36 ++
          (bytesToByteArray optRand ++ ByteArray.mk msg.toArray) := by
      apply toByteArray_eq_of_toList_data_eq
      simp [ByteArray.data_append, sha2HmacInnerString, xorConst_toList, hkey]
    have hout : ∀ d : ByteArray, (sha2HmacOuterString vp skPrf d.data.toList).toByteArray =
        xorConst (hmacKey0 (bytesToByteArray skPrf)) 0x5c ++ d := by
      intro d
      apply toByteArray_eq_of_toList_data_eq
      simp [ByteArray.data_append, sha2HmacOuterString, xorConst_toList, hkey]
    simp only [h16, ite_true]
    rw [toList_byteArrayPrefixOrZero_of_le (by simp [hmacSha256]; omega), hw, hin, hout]
    simp [hmacSha256, sha2Hash]
    omega
  · have hw : sha2Wide vp = true := by simp [sha2Wide, h16]
    have hkey : (hmacKey0Sha512 (bytesToByteArray skPrf)).data.toList =
        sha2HmacKey vp skPrf := by
      rw [hmacKey0Sha512_toList _ (by omega), hsz]
      simp [sha2HmacKey, hw, sha2BlockLen]
    have hin : (sha2HmacInnerString vp skPrf optRand msg).toByteArray =
        xorConst (hmacKey0Sha512 (bytesToByteArray skPrf)) 0x36 ++
          (bytesToByteArray optRand ++ ByteArray.mk msg.toArray) := by
      apply toByteArray_eq_of_toList_data_eq
      simp [ByteArray.data_append, sha2HmacInnerString, xorConst_toList, hkey]
    have hout : ∀ d : ByteArray, (sha2HmacOuterString vp skPrf d.data.toList).toByteArray =
        xorConst (hmacKey0Sha512 (bytesToByteArray skPrf)) 0x5c ++ d := by
      intro d
      apply toByteArray_eq_of_toList_data_eq
      simp [ByteArray.data_append, sha2HmacOuterString, xorConst_toList, hkey]
    simp only [h16, ite_false]
    rw [toList_byteArrayPrefixOrZero_of_le (by simp [hmacSha512]; omega), hw, hin, hout]
    simp [hmacSha512, sha2Hash]

/-! ## The programs answered by SHA-256 and SHA-512 -/

/-- A query of the SHA-2 oracle answered by `sha2Answer`. -/
theorem simulateQ_sha2Answer_sha2Query (x : Sha2Input) :
    simulateQ (unifFwdAnswerImpl sha2Answer) (sha2Query x) =
      (pure (sha2Answer x) : ProbComp (Bytes 64)) := by
  simp [sha2Query, unifFwdAnswerImpl, QueryImpl.simulateQ_add_liftM_query_right]
  rfl

/-- A read of a query of the SHA-2 oracle answered by `sha2Answer`. -/
theorem simulateQ_sha2Answer_map_sha2Query {β : Type} (h : Bytes 64 → β) (x : Sha2Input) :
    simulateQ (unifFwdAnswerImpl sha2Answer) (h <$> sha2Query x) =
      (pure (h (sha2Answer x)) : ProbComp β) := by
  rw [simulateQ_map, simulateQ_sha2Answer_sha2Query, map_pure]

/-- A list of reads of queries of the SHA-2 oracle answered by `sha2Answer`. -/
theorem simulateQ_sha2Answer_mapM {α β : Type} (l : List α) (h : Bytes 64 → β)
    (g : α → Sha2Input) :
    simulateQ (unifFwdAnswerImpl sha2Answer) (l.mapM fun a => h <$> sha2Query (g a)) =
      (pure (l.map fun a => h (sha2Answer (g a))) : ProbComp (List β)) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.mapM_cons, simulateQ_sha2Answer_sha2Query, ih]

/-- The tweakable hash over the SHA-2 oracle, answered by `sha2Answer`, is FIPS 205's SHA-2
tweakable hash. -/
theorem simulateQ_sha2Answer_thash (hn : vp.params.n ≤ 32) (pkSeed : Bytes vp.params.n)
    (adrsKey : Bytes 22) (xs : List (Bytes vp.params.n)) :
    simulateQ (unifFwdAnswerImpl sha2Answer) (prefixBytes vp.params.n <$>
        sha2Query (sha2ThashTag vp xs.length, sha2ThashString vp pkSeed adrsKey xs)) =
      (pure (sha2Thash vp.params pkSeed adrsKey xs) : ProbComp (Bytes vp.params.n)) := by
  rw [simulateQ_sha2Answer_map_sha2Query, prefixBytes_sha2Answer_thash hn pkSeed adrsKey xs]

/-- `H_msg` over the SHA-2 oracle, answered by `sha2Answer`, is FIPS 205's SHA-2 `H_msg`. -/
theorem simulateQ_sha2Answer_sha2HmsgProg (r pkSeed pkRoot : Bytes vp.params.n)
    (msg : List Byte) :
    simulateQ (unifFwdAnswerImpl sha2Answer) (sha2HmsgProg vp r pkSeed pkRoot msg) =
      (pure (sha2Hmsg vp.params r pkSeed pkRoot msg) : ProbComp (Bytes vp.params.m)) := by
  simp only [sha2HmsgProg, simulateQ_bind, simulateQ_sha2Answer_map_sha2Query, pure_bind,
    simulateQ_sha2Answer_mapM, simulateQ_pure]
  congr 1
  apply Vector.toList_inj.mp
  rw [toList_sha2Hmsg]
  have hseed : ∀ c : ℕ, (sha2MgfString vp r pkSeed
      (sha2Hash (sha2Wide vp) (sha2HmsgString vp r pkSeed pkRoot msg).toByteArray).data.toList
        c).toByteArray =
      bytesToByteArray r ++ bytesToByteArray pkSeed ++
        sha2Hash (sha2Wide vp) (sha2HmsgString vp r pkSeed pkRoot msg).toByteArray ++
          u32be c.toUInt32 := by
    intro c
    apply toByteArray_eq_of_toList_data_eq
    simp [ByteArray.data_append, sha2MgfString, mgfCounter]
  rw [List.range_eq_range', List.map_map, ← List.flatMap_def]
  rw [List.flatMap_congr (g := fun c =>
      (sha2Hash (sha2Wide vp) (bytesToByteArray r ++ bytesToByteArray pkSeed ++
          sha2Hash (sha2Wide vp) (sha2HmsgString vp r pkSeed pkRoot msg).toByteArray ++
          u32be c.toUInt32)).data.toList)
    (fun c _ => by
      simp only [Function.comp_apply, toList_prefixBytes_digest_sha2Answer, hseed])]
  rw [toList_bytesOfList_of_le]
  rw [length_flatMap_sha2Hash]
  simp only [sha2MgfBlocks]
  have hd : 0 < sha2DigestLen (sha2Wide vp) := by cases sha2Wide vp <;> simp [sha2DigestLen]
  have := Nat.div_add_mod (vp.params.m + sha2DigestLen (sha2Wide vp) - 1)
    (sha2DigestLen (sha2Wide vp))
  have := Nat.mod_lt (vp.params.m + sha2DigestLen (sha2Wide vp) - 1) hd
  rw [Nat.mul_comm]
  omega

/-- `PRF_msg` over the SHA-2 oracle, answered by `sha2Answer`, is FIPS 205's SHA-2 `PRF_msg`. -/
theorem simulateQ_sha2Answer_sha2PrfMsgProg (hn : vp.params.n ≤ 32)
    (skPrf optRand : Bytes vp.params.n) (msg : List Byte) :
    simulateQ (unifFwdAnswerImpl sha2Answer) (sha2PrfMsgProg vp skPrf optRand msg) =
      (pure (sha2PRFmsg skPrf optRand msg) : ProbComp (Bytes vp.params.n)) := by
  simp only [sha2PrfMsgProg, simulateQ_bind, simulateQ_sha2Answer_map_sha2Query, pure_bind]
  congr 1
  have hk : vp.params.n ≤ sha2DigestLen (sha2Wide vp) := by
    cases sha2Wide vp <;> simp [sha2DigestLen] <;> omega
  apply Vector.toList_inj.mp
  rw [toList_prefixBytes_sha2Answer _ _ hk, toList_sha2PRFmsg hn,
    toList_prefixBytes_digest_sha2Answer]

/-- **Each hash query of the SHA-2 model, answered by SHA-256 and SHA-512, is FIPS 205's SHA-2
hash function**: at node widths `n ≤ 32`, evaluating `romScheme`'s typed queries by
`sha2Impl` and answering the SHA-2 oracle by `sha2Answer` answers them by
`sha2RomPrimitives`. -/
theorem unifFwdAnswerImpl_sha2Answer_compose_sha2Impl (hn : vp.params.n ≤ 32) :
    unifFwdAnswerImpl sha2Answer ∘ₛ sha2Impl vp =
      unifFwdAnswerImpl (romAnswer (sha2RomPrimitives vp.params)) := by
  ext t : 1
  rcases t with n | (q | q)
  · simp [sha2Impl, unifFwdAnswerImpl, QueryImpl.simulateQ_add_liftM_query_left]
  · cases q with
    | thash pkSeed adrsKey xs =>
        simp only [QueryImpl.apply_compose, sha2Impl, sha2HashImpl, unifFwdAnswerImpl,
          QueryImpl.add_apply_inr]
        exact simulateQ_sha2Answer_thash hn pkSeed adrsKey xs
    | hmsg r pkSeed pkRoot msg =>
        simp only [QueryImpl.apply_compose, sha2Impl, sha2HashImpl, unifFwdAnswerImpl,
          QueryImpl.add_apply_inr]
        exact simulateQ_sha2Answer_sha2HmsgProg r pkSeed pkRoot msg
  · simp only [QueryImpl.apply_compose, sha2Impl, sha2HashImpl, unifFwdAnswerImpl,
      QueryImpl.add_apply_inr]
    exact simulateQ_sha2Answer_sha2PrfMsgProg hn q.skPrf q.optRand q.msg

/-! ## Scheme conformance -/

/-- **The SHA-2 model answered by SHA-256 and SHA-512 is FIPS 205.** At node widths `n ≤ 32`,
`sha2RomScheme` with its oracle answered by `sha2Answer` is FIPS 205's SHA-2 internal key
generation, signing and verification, with `PRF` the tweakable hash at a singleton block
(`sha2RomPrimitives`, equal to `sha2Primitives` on the checked SHA-2 domain). -/
theorem sha2RomScheme_map_sha2Answer (hn : vp.params.n ≤ 32)
    (optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y)
    (pkSeedDist : ProbComp (sha2Core vp).PkSeed) :
    (sha2RomScheme vp optRand pkSeedDist).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) =
      internalAlg vp (sha2RomPrimitives vp.params) optRand pkSeedDist := by
  rw [← romScheme_map_romAnswer (sha2RomPrimitives vp.params) (Equiv.refl _)
    (fun _ _ _ _ => rfl) optRand pkSeedDist,
    ← unifFwdAnswerImpl_sha2Answer_compose_sha2Impl hn]
  apply SignatureAlg.ext
  · simp [sha2RomScheme]
  · funext pk sk msg
    simp [sha2RomScheme]
  · funext pk msg sig
    simp [sha2RomScheme]

end SLHDSA.Security
