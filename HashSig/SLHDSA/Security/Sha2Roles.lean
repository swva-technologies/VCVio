/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Model
public import HashSig.SLHDSA.Security.ByteRouter

/-!
# SHA-2 strings by role

`sha2RomScheme` queries one random oracle on tagged byte strings at six kinds of FIPS 205 §11.2
layout. This module names them, as the index type `Sha2Role` of a family of typed random oracles
`sha2RoleSpec`, and reads a string back as the role it lays out.

## Roles

* `thash`: the tweakable-hash string `PK.seed ‖ 0^(b - n) ‖ ADRSc ‖ M_1 ‖ … ‖ M_ℓ`, answered at
  `n` bytes;
* `hmsg`: a string `R ‖ PK.seed ‖ rest` of the wide function, answered at its digest length `|d|`:
  both the inner `H_msg` string, at `rest = PK.root ‖ M`, and the MGF1 string, at
  `rest = d ‖ ctr`;
* `inner`: the inner HMAC string `(K ⊕ ipad) ‖ opt_rand ‖ M`, answered at `|d|` bytes;
* `outer`: the outer HMAC string `(K ⊕ opad) ‖ e`, answered at `n` bytes;
* `other`: any string, answered at `64` bytes.

`sha2RoleImpl` evaluates the three SLH-DSA oracles over the roles: the tweakable hash by one
`thash` query, `H_msg` by an `hmsg` query for the digest and the `hmsg` queries of MGF1 at its
answer, `PRF_msg` by an `inner` query and an `outer` query at its answer.

The inner `H_msg` string and the MGF1 strings share a role because the router cannot tell them
apart: it reads strings at the public seed alone, before `PK.root` is drawn, and an MGF1 string
`R ‖ PK.seed ‖ d ‖ ctr` is the inner `H_msg` string at any root that begins `d`.

## The router

`sha2Classify vp pkSeed x` reads a string `x` at the public seed by the first rule that applies:

1. `x` is a tweakable-hash string at `PK.seed` with an honest address key: that `thash` role;
2. `x` is a string `R ‖ PK.seed ‖ rest` of the wide function: that `hmsg` role;
3. `x` is an inner HMAC string: that `inner` role;
4. `x` is an outer HMAC string: that `outer` role;
5. otherwise the `other` role at `x`.

Each rule checks that the role it reads lays the string out (`Sha2Role.encode`), so the router
reads every string as a role that encodes it (`encode_sha2Classify`).

## Main statements

* `sha2Encoding`: the encoding of the roles into the SHA-2 oracle, routed by `sha2Classify`.
* `encodeImpl_sha2Encoding_compose_sha2RoleImpl`: evaluating over the roles and encoding them is
  `sha2Impl`.
* the route-fixedness lemmas of honest roles, at a public seed that is not weak
  (`IsWeakSha2Seed`).
-/

public section

open OracleComp OracleSpec SignatureAlg

namespace SLHDSA.Security

open Concrete

variable (vp : ValidatedParams)

/-! ## Roles -/

/-- **The roles of SHA-2 strings**: the queries of the SHA-2 oracle that SLH-DSA makes, by the
layout of their string, and every other string. -/
inductive Sha2Role where
  /-- The tweakable-hash string at a public seed, an address key and input blocks. -/
  | thash (pkSeed : Bytes vp.params.n) (adrsKey : Bytes 22) (xs : List (Bytes vp.params.n))
  /-- The string `R ‖ PK.seed ‖ rest` of the wide function: the inner `H_msg` string and the MGF1
  strings. -/
  | hmsg (r pkSeed : Bytes vp.params.n) (rest : List Byte)
  /-- The inner HMAC string `(K ⊕ ipad) ‖ opt_rand ‖ M`. -/
  | inner (skPrf optRand : Bytes vp.params.n) (msg : List Byte)
  /-- The outer HMAC string `(K ⊕ opad) ‖ e`. -/
  | outer (skPrf : Bytes vp.params.n) (e : Bytes (sha2Dl vp))
  /-- Any other string. -/
  | other (x : Sha2Input)
  deriving DecidableEq

/-- The typed answer of a role: `n` bytes at `thash` and `outer`, the digest length at `hmsg` and
`inner`, `64` bytes at `other`. -/
@[expose] def Sha2Role.Range : Sha2Role vp → Type
  | .thash .. => Bytes vp.params.n
  | .hmsg .. => Bytes (sha2Dl vp)
  | .inner .. => Bytes (sha2Dl vp)
  | .outer .. => Bytes vp.params.n
  | .other _ => Bytes 64

/-- **The role oracles**: one random oracle per role, with the role's typed answer. -/
abbrev sha2RoleSpec : OracleSpec (Sha2Role vp) := OracleSpec.ofFn (Sha2Role.Range vp)

instance : ∀ t, SampleableType ((sha2RoleSpec vp).Range t)
  | .thash .. => inferInstanceAs (SampleableType (Bytes vp.params.n))
  | .hmsg .. => inferInstanceAs (SampleableType (Bytes (sha2Dl vp)))
  | .inner .. => inferInstanceAs (SampleableType (Bytes (sha2Dl vp)))
  | .outer .. => inferInstanceAs (SampleableType (Bytes vp.params.n))
  | .other _ => inferInstanceAs (SampleableType (Bytes 64))

/-- The string a role lays out, at FIPS 205 §11.2. -/
@[expose] def Sha2Role.encode : Sha2Role vp → Sha2Input
  | .thash s k xs => (sha2ThashTag vp xs.length, sha2ThashString vp s k xs)
  | .hmsg r s rest => (sha2Wide vp, r.toList ++ s.toList ++ rest)
  | .inner k o msg => (sha2Wide vp, sha2HmacInnerString vp k o msg)
  | .outer k e => (sha2Wide vp, sha2HmacOuterString vp k e.toList)
  | .other x => x

/-! ## Reading roles -/

/-- The tweakable-hash role a string would lay out: the public seed its first `n` bytes, the
address key the `22` bytes after the block width of its function, the input blocks the rest. -/
@[expose] def decodeThash (x : Sha2Input) : Sha2Role vp :=
  .thash (bytesOfList vp.params.n x.2) (bytesOfList 22 (x.2.drop (sha2BlockLen x.1)))
    (bytesBlocks vp.params.n ((x.2.drop (sha2BlockLen x.1 + 22)).length / vp.params.n)
      (x.2.drop (sha2BlockLen x.1 + 22)))

/-- The `hmsg` role a string would lay out. -/
@[expose] def decodeHmsg (x : Sha2Input) : Sha2Role vp :=
  .hmsg (bytesOfList vp.params.n x.2) (bytesOfList vp.params.n (x.2.drop vp.params.n))
    (x.2.drop (2 * vp.params.n))

/-- The `inner` role a string would lay out. -/
@[expose] def decodeInner (x : Sha2Input) : Sha2Role vp :=
  .inner (bytesOfList vp.params.n (x.2.map (· ^^^ 0x36)))
    (bytesOfList vp.params.n (x.2.drop (sha2BlockLen (sha2Wide vp))))
    (x.2.drop (sha2BlockLen (sha2Wide vp) + vp.params.n))

/-- The `outer` role a string would lay out. -/
@[expose] def decodeOuter (x : Sha2Input) : Sha2Role vp :=
  .outer (bytesOfList vp.params.n (x.2.map (· ^^^ 0x5c)))
    (bytesOfList (sha2Dl vp) (x.2.drop (sha2BlockLen (sha2Wide vp))))

variable (pkSeed : (sha2Core vp).PkSeed)

/-- **Rule 1**: a tweakable-hash string at `PK.seed` with an honest address key. -/
@[expose] def IsThashInput (x : Sha2Input) : Prop :=
  (decodeThash vp x).encode vp = x ∧ bytesOfList vp.params.n x.2 = pkSeed ∧
    IsHonestKey vp (sha2Core vp) (bytesOfList 22 (x.2.drop (sha2BlockLen x.1)))

/-- **Rule 2**: a string `R ‖ PK.seed ‖ rest` of the wide function. -/
@[expose] def IsHmsgInput (x : Sha2Input) : Prop :=
  (decodeHmsg vp x).encode vp = x ∧ bytesOfList vp.params.n (x.2.drop vp.params.n) = pkSeed

/-- **Rule 3**: an inner HMAC string. -/
@[expose] def IsInnerInput (x : Sha2Input) : Prop := (decodeInner vp x).encode vp = x

/-- **Rule 4**: an outer HMAC string. -/
@[expose] def IsOuterInput (x : Sha2Input) : Prop := (decodeOuter vp x).encode vp = x

noncomputable instance (x : Sha2Input) : Decidable (IsThashInput vp pkSeed x) := Classical.dec _
noncomputable instance (x : Sha2Input) : Decidable (IsHmsgInput vp pkSeed x) := Classical.dec _
instance (x : Sha2Input) : Decidable (IsInnerInput vp x) := inferInstanceAs (Decidable (_ = _))
instance (x : Sha2Input) : Decidable (IsOuterInput vp x) := inferInstanceAs (Decidable (_ = _))

/-- **The router of SHA-2 strings at the public seed**, by the first of rules 1 to 4 that
applies, and the `other` role otherwise. -/
@[expose] noncomputable def sha2Classify (x : Sha2Input) : Sha2Role vp :=
  if IsThashInput vp pkSeed x then decodeThash vp x
  else if IsHmsgInput vp pkSeed x then decodeHmsg vp x
  else if IsInnerInput vp x then decodeInner vp x
  else if IsOuterInput vp x then decodeOuter vp x
  else .other x

variable {vp pkSeed}

/-- **The router reads a string as a role that lays it out.** -/
theorem encode_sha2Classify (x : Sha2Input) : (sha2Classify vp pkSeed x).encode vp = x := by
  unfold sha2Classify
  split_ifs with h₁ h₂ h₃ h₄
  · exact h₁.1
  · exact h₂.1
  · exact h₃
  · exact h₄
  · rfl

/-! ## Reading back the roles -/

/-- Every block width is at least `64` bytes. -/
theorem sixtyFour_le_sha2BlockLen (w : Bool) : 64 ≤ sha2BlockLen w := by
  cases w <;> simp [sha2BlockLen]

/-- Every digest length is at least `32` and at most `64` bytes. -/
theorem thirtyTwo_le_sha2DigestLen (w : Bool) : 32 ≤ sha2DigestLen w ∧ sha2DigestLen w ≤ 64 := by
  cases w <;> simp [sha2DigestLen]

/-- The blocks of `n` bytes of a concatenation of byte vectors of `n` bytes are those vectors. -/
theorem bytesBlocks_flatten {k : ℕ} (xs : List (Bytes k)) :
    bytesBlocks k xs.length (xs.map Vector.toList).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.length_cons, bytesBlocks, List.map_cons, List.flatten_cons,
        bytesOfList_append_of_length_eq (by simp), bytesOfList_toList,
        List.drop_left' (by simp), ih]

/-- Dropping a prefix of known length. -/
theorem drop_append_of_length_eq {l₁ l₂ : List Byte} {k : ℕ} (h : l₁.length = k) :
    (l₁ ++ l₂).drop k = l₂ := by
  subst h; exact List.drop_left

/-- A tweakable-hash role is read back from its string. -/
theorem decodeThash_encode (hn : vp.params.n ≤ 32) (hpos : 0 < vp.params.n)
    (s : Bytes vp.params.n) (k : Bytes 22) (xs : List (Bytes vp.params.n)) :
    decodeThash vp ((Sha2Role.thash s k xs).encode vp) = .thash s k xs := by
  have hb := sixtyFour_le_sha2BlockLen (sha2ThashTag vp xs.length)
  have hpre : (s.toList ++ List.replicate (sha2BlockLen (sha2ThashTag vp xs.length) -
      vp.params.n) 0).length = sha2BlockLen (sha2ThashTag vp xs.length) := by simp; omega
  simp only [decodeThash, Sha2Role.encode, sha2ThashString]
  have h₁ : bytesOfList vp.params.n (s.toList ++ List.replicate (sha2BlockLen
      (sha2ThashTag vp xs.length) - vp.params.n) 0 ++ k.toList ++
        (xs.map Vector.toList).flatten) = s := by
    rw [List.append_assoc, List.append_assoc, bytesOfList_append_of_length_eq (by simp),
      bytesOfList_toList]
  have h₂ : (s.toList ++ List.replicate (sha2BlockLen (sha2ThashTag vp xs.length) -
      vp.params.n) 0 ++ k.toList ++ (xs.map Vector.toList).flatten).drop
        (sha2BlockLen (sha2ThashTag vp xs.length)) =
        k.toList ++ (xs.map Vector.toList).flatten := by
    rw [List.append_assoc _ k.toList, drop_append_of_length_eq hpre]
  have h₃ : (s.toList ++ List.replicate (sha2BlockLen (sha2ThashTag vp xs.length) -
      vp.params.n) 0 ++ k.toList ++ (xs.map Vector.toList).flatten).drop
        (sha2BlockLen (sha2ThashTag vp xs.length) + 22) = (xs.map Vector.toList).flatten := by
    rw [← List.drop_drop, h₂, drop_append_of_length_eq (by simp)]
  have hlen : (xs.map Vector.toList).flatten.length / vp.params.n = xs.length := by
    rw [List.length_flatten, List.map_map]
    have : (xs.map (List.length ∘ Vector.toList)) = xs.map fun _ => vp.params.n := by
      apply List.map_congr_left; intro x _; simp
    rw [this, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_div_cancel _ hpos]
  rw [h₁, h₂, h₃, hlen, bytesOfList_append_of_length_eq (by simp), bytesOfList_toList,
    bytesBlocks_flatten]

/-- An `hmsg` role is read back from its string. -/
theorem decodeHmsg_encode (r s : Bytes vp.params.n) (rest : List Byte) :
    decodeHmsg vp ((Sha2Role.hmsg r s rest).encode vp) = .hmsg r s rest := by
  simp only [decodeHmsg, Sha2Role.encode, List.append_assoc]
  rw [bytesOfList_append_of_length_eq (by simp), bytesOfList_toList,
    drop_append_of_length_eq (by simp), bytesOfList_append_of_length_eq (by simp),
    bytesOfList_toList, two_mul, ← List.drop_drop, drop_append_of_length_eq (by simp),
    drop_append_of_length_eq (by simp)]

/-- XOR with a constant byte twice is the identity. -/
theorem map_xor_map_xor (l : List Byte) (c : Byte) : (l.map (· ^^^ c)).map (· ^^^ c) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro a _
  simp [UInt8.xor_assoc]

/-- The HMAC key block has the block width of the wide function. -/
theorem length_sha2HmacKey (hn : vp.params.n ≤ 32) (k : Bytes vp.params.n) :
    (sha2HmacKey vp k).length = sha2BlockLen (sha2Wide vp) := by
  have := sixtyFour_le_sha2BlockLen (sha2Wide vp)
  simp [sha2HmacKey]; omega

/-- An `inner` role is read back from its string. -/
theorem decodeInner_encode (hn : vp.params.n ≤ 32) (k o : Bytes vp.params.n) (msg : List Byte) :
    decodeInner vp ((Sha2Role.inner k o msg).encode vp) = .inner k o msg := by
  simp only [decodeInner, Sha2Role.encode, sha2HmacInnerString, List.append_assoc, List.map_append,
    map_xor_map_xor]
  rw [sha2HmacKey, List.append_assoc, bytesOfList_append_of_length_eq (by simp), bytesOfList_toList,
    drop_append_of_length_eq (by have := sixtyFour_le_sha2BlockLen (sha2Wide vp); simp; omega),
    bytesOfList_append_of_length_eq (by simp), bytesOfList_toList, ← List.drop_drop,
    drop_append_of_length_eq (by have := sixtyFour_le_sha2BlockLen (sha2Wide vp); simp; omega),
    drop_append_of_length_eq (by simp)]

/-- An `outer` role is read back from its string. -/
theorem decodeOuter_encode (hn : vp.params.n ≤ 32) (k : Bytes vp.params.n)
    (e : Bytes (sha2Dl vp)) :
    decodeOuter vp ((Sha2Role.outer k e).encode vp) = .outer k e := by
  simp only [decodeOuter, Sha2Role.encode, sha2HmacOuterString, List.map_append,
    map_xor_map_xor]
  rw [sha2HmacKey, List.append_assoc, bytesOfList_append_of_length_eq (by simp), bytesOfList_toList,
    drop_append_of_length_eq (by have := sixtyFour_le_sha2BlockLen (sha2Wide vp); simp; omega),
    bytesOfList_toList]


/-! ## Which rule fires on a string -/

/-- **A weak public seed**: all zero bytes, all `0x36` or all `0x5c`, the bytes that follow the
first `n` bytes of a tweakable-hash string and of the two HMAC strings. -/
@[expose] def IsWeakSha2Seed (s : Bytes vp.params.n) : Prop :=
  s.toList = List.replicate vp.params.n 0 ∨ s.toList = List.replicate vp.params.n 0x36 ∨
    s.toList = List.replicate vp.params.n 0x5c

/-- The second block of `n` bytes of a tweakable-hash string is zero. -/
theorem take_drop_sha2ThashString (hn : vp.params.n ≤ 32) (s : Bytes vp.params.n)
    (k : Bytes 22) (xs : List (Bytes vp.params.n)) :
    ((sha2ThashString vp s k xs).drop vp.params.n).take vp.params.n =
      List.replicate vp.params.n 0 := by
  have hb := sixtyFour_le_sha2BlockLen (sha2ThashTag vp xs.length)
  rw [sha2ThashString, List.append_assoc, List.append_assoc, drop_append_of_length_eq (by simp),
    List.take_append_of_le_length (by simp; omega), List.take_replicate]
  congr 1; omega

/-- The second block of `n` bytes of an HMAC string is the pad byte. -/
theorem take_drop_map_sha2HmacKey (hn : vp.params.n ≤ 32) (k : Bytes vp.params.n) (c : Byte)
    (rest : List Byte) :
    (((sha2HmacKey vp k).map (· ^^^ c) ++ rest).drop vp.params.n).take vp.params.n =
      List.replicate vp.params.n c := by
  have hb := sixtyFour_le_sha2BlockLen (sha2Wide vp)
  rw [sha2HmacKey, List.map_append, List.append_assoc, drop_append_of_length_eq (by simp),
    List.take_append_of_le_length (by simp; omega), List.map_replicate, List.take_replicate]
  simp only [UInt8.zero_xor]
  congr 1; omega

/-- A string read by rule 1 has the second block of `n` bytes zero. -/
theorem take_drop_of_isThashInput (hn : vp.params.n ≤ 32) {x : Sha2Input}
    (h : IsThashInput vp pkSeed x) :
    (x.2.drop vp.params.n).take vp.params.n = List.replicate vp.params.n 0 := by
  have h₁ := congrArg Prod.snd h.1
  rw [decodeThash, Sha2Role.encode] at h₁
  rw [← h₁, take_drop_sha2ThashString hn]

/-- A string read by rule 3 has the second block of `n` bytes `0x36`. -/
theorem take_drop_of_isInnerInput (hn : vp.params.n ≤ 32) {x : Sha2Input}
    (h : IsInnerInput vp x) :
    (x.2.drop vp.params.n).take vp.params.n = List.replicate vp.params.n 0x36 := by
  have h₁ := congrArg Prod.snd h
  rw [decodeInner, Sha2Role.encode, sha2HmacInnerString, List.append_assoc] at h₁
  rw [← h₁, take_drop_map_sha2HmacKey hn]

/-- The second block of `n` bytes of a string, read as a node. -/
theorem bytesOfList_drop_eq_of_take_drop {l : List Byte} {c : Byte} {s : Bytes vp.params.n}
    (h : (l.drop vp.params.n).take vp.params.n = List.replicate vp.params.n c)
    (hs : bytesOfList vp.params.n (l.drop vp.params.n) = s) :
    s.toList = List.replicate vp.params.n c := by
  rw [← hs, ← bytesOfList_take, h, toList_bytesOfList_of_le (by simp),
    List.take_of_length_le (by simp)]


/-- The first `n` bytes of the first `k ≥ n` bytes of a string are its first `n` bytes. -/
theorem prefixBytes_bytesOfList {k j : ℕ} (h : j ≤ k) (l : List Byte) :
    prefixBytes j (bytesOfList k l) = bytesOfList j l := by
  ext i hi
  simp [prefixBytes, bytesOfList, List.getD_eq_getElem?_getD, show i < k by omega]

/-! ## Honest roles are read back -/

/-- Replicated bytes of two different values differ in a positive length. -/
theorem replicate_ne_replicate {k : ℕ} (hk : 0 < k) {a b : Byte} (hab : a ≠ b) :
    List.replicate k a ≠ List.replicate k b := by
  intro h
  exact hab (List.replicate_inj.1 h |>.2.resolve_left (by omega))

/-- **Tweakable-hash roles at the public seed and an honest key are read back.** -/
theorem sha2Classify_encode_thash (hn : vp.params.n ≤ 32) (hpos : 0 < vp.params.n)
    {k : Bytes 22} (hk : IsHonestKey vp (sha2Core vp) k) (xs : List (Bytes vp.params.n)) :
    sha2Classify vp pkSeed ((Sha2Role.thash pkSeed k xs).encode vp) = .thash pkSeed k xs := by
  have hd := decodeThash_encode hn hpos pkSeed k xs
  have hinj := hd
  rw [decodeThash] at hinj
  obtain ⟨h₁, h₂, -⟩ := Sha2Role.thash.inj hinj
  have hr : IsThashInput vp pkSeed ((Sha2Role.thash pkSeed k xs).encode vp) :=
    ⟨by rw [hd], h₁, by rw [h₂]; exact hk⟩
  simp only [sha2Classify, hr, ↓reduceIte]
  exact hd

/-- **`hmsg` roles at the public seed are read back** at a public seed that is not weak. -/
theorem sha2Classify_encode_hmsg (hn : vp.params.n ≤ 32) (hw : ¬IsWeakSha2Seed pkSeed)
    (r : Bytes vp.params.n) (rest : List Byte) :
    sha2Classify vp pkSeed ((Sha2Role.hmsg r pkSeed rest).encode vp) = .hmsg r pkSeed rest := by
  have hd := decodeHmsg_encode r pkSeed rest
  have hinj := hd
  rw [decodeHmsg] at hinj
  obtain ⟨-, h₂, -⟩ := Sha2Role.hmsg.inj hinj
  have h₁ : ¬IsThashInput vp pkSeed ((Sha2Role.hmsg r pkSeed rest).encode vp) :=
    fun h => hw (.inl (bytesOfList_drop_eq_of_take_drop (take_drop_of_isThashInput hn h) h₂))
  have hr : IsHmsgInput vp pkSeed ((Sha2Role.hmsg r pkSeed rest).encode vp) := ⟨by rw [hd], h₂⟩
  simp only [sha2Classify, h₁, hr, ↓reduceIte]
  exact hd

/-- **`inner` roles are read back** at a public seed that is not weak. -/
theorem sha2Classify_encode_inner (hn : vp.params.n ≤ 32) (hpos : 0 < vp.params.n)
    (hw : ¬IsWeakSha2Seed pkSeed) (k o : Bytes vp.params.n) (msg : List Byte) :
    sha2Classify vp pkSeed ((Sha2Role.inner k o msg).encode vp) = .inner k o msg := by
  have hd := decodeInner_encode hn k o msg
  have hpad : ((((Sha2Role.inner k o msg).encode vp).2.drop vp.params.n).take vp.params.n) =
      List.replicate vp.params.n 0x36 := by
    simp only [Sha2Role.encode, sha2HmacInnerString, List.append_assoc]
    exact take_drop_map_sha2HmacKey hn k 0x36 _
  have h₁ : ¬IsThashInput vp pkSeed ((Sha2Role.inner k o msg).encode vp) := fun h =>
    replicate_ne_replicate hpos (by decide) ((take_drop_of_isThashInput hn h).symm.trans hpad)
  have h₂ : ¬IsHmsgInput vp pkSeed ((Sha2Role.inner k o msg).encode vp) := fun h =>
    hw (.inr (.inl (bytesOfList_drop_eq_of_take_drop hpad h.2)))
  have hr : IsInnerInput vp ((Sha2Role.inner k o msg).encode vp) := by
    rw [IsInnerInput, hd]
  simp only [sha2Classify, h₁, h₂, hr, ↓reduceIte]
  exact hd

/-- **`outer` roles are read back** at a public seed that is not weak. -/
theorem sha2Classify_encode_outer (hn : vp.params.n ≤ 32) (hpos : 0 < vp.params.n)
    (hw : ¬IsWeakSha2Seed pkSeed) (k : Bytes vp.params.n) (e : Bytes (sha2Dl vp)) :
    sha2Classify vp pkSeed ((Sha2Role.outer k e).encode vp) = .outer k e := by
  have hd := decodeOuter_encode hn k e
  have hpad : ((((Sha2Role.outer k e).encode vp).2.drop vp.params.n).take vp.params.n) =
      List.replicate vp.params.n 0x5c := by
    simp only [Sha2Role.encode, sha2HmacOuterString]
    exact take_drop_map_sha2HmacKey hn k 0x5c _
  have h₁ : ¬IsThashInput vp pkSeed ((Sha2Role.outer k e).encode vp) := fun h =>
    replicate_ne_replicate hpos (by decide) ((take_drop_of_isThashInput hn h).symm.trans hpad)
  have h₂ : ¬IsHmsgInput vp pkSeed ((Sha2Role.outer k e).encode vp) := fun h =>
    hw (.inr (.inr (bytesOfList_drop_eq_of_take_drop hpad h.2)))
  have h₃ : ¬IsInnerInput vp ((Sha2Role.outer k e).encode vp) := fun h =>
    replicate_ne_replicate hpos (by decide) ((take_drop_of_isInnerInput hn h).symm.trans hpad)
  have hr : IsOuterInput vp ((Sha2Role.outer k e).encode vp) := by
    rw [IsOuterInput, hd]
  simp only [sha2Classify, h₁, h₂, h₃, hr, ↓reduceIte]
  exact hd


/-! ## The encoding -/

variable (vp) in
/-- What a `64`-byte answer of the SHA-2 oracle holds beyond the typed answer of a role. -/
@[expose] def Sha2Tail : Sha2Role vp → Type
  | .thash .. => Bytes (64 - vp.params.n)
  | .hmsg .. => Bytes (64 - sha2Dl vp)
  | .inner .. => Bytes (64 - sha2Dl vp)
  | .outer .. => Bytes (64 - vp.params.n)
  | .other _ => Unit

variable (vp) in
instance : ∀ t, SampleableType (Sha2Tail vp t)
  | .thash .. => inferInstanceAs (SampleableType (Bytes (64 - vp.params.n)))
  | .hmsg .. => inferInstanceAs (SampleableType (Bytes (64 - sha2Dl vp)))
  | .inner .. => inferInstanceAs (SampleableType (Bytes (64 - sha2Dl vp)))
  | .outer .. => inferInstanceAs (SampleableType (Bytes (64 - vp.params.n)))
  | .other _ => inferInstanceAs (SampleableType Unit)

/-- A `64`-byte answer split, at each role, into the role's typed answer, its first bytes, and the
tail. -/
@[expose] def sha2Split (hn : vp.params.n ≤ 32) :
    (t : Sha2Role vp) → Bytes 64 ≃ (sha2RoleSpec vp).Range t × Sha2Tail vp t
  | .thash .. => splitBytes (by omega)
  | .hmsg .. => splitBytes (thirtyTwo_le_sha2DigestLen (sha2Wide vp)).2
  | .inner .. => splitBytes (thirtyTwo_le_sha2DigestLen (sha2Wide vp)).2
  | .outer .. => splitBytes (by omega)
  | .other _ => (Equiv.prodPUnit _).symm

variable (vp) in
/-- **The SHA-2 encoding of the roles at a public seed.** A role is encoded at its FIPS 205
§11.2 layout (`Sha2Role.encode`); its typed answer is the first bytes of the `64`-byte answer of
the SHA-2 oracle; raw strings are read by the router `sha2Classify` at the public seed. -/
@[expose] noncomputable def sha2Encoding (hn : vp.params.n ≤ 32)
    (pkSeed : (sha2Core vp).PkSeed) :
    RandomOracleEncoding (sha2RoleSpec vp) Sha2Input (Bytes 64) :=
  RandomOracleEncoding.ofSplit (Sha2Role.encode vp) (fun x => some (sha2Classify vp pkSeed x))
    (fun h => by cases Option.some.inj h; exact encode_sha2Classify _) (fun _ => rfl)
    (sha2Split hn)

/-! ## The three oracles over the roles -/

variable (vp) in
/-- An `hmsg` query. -/
@[expose] noncomputable def hmsgQuery (r s : Bytes vp.params.n) (rest : List Byte) :
    OracleComp (unifSpec + sha2RoleSpec vp) (Bytes (sha2Dl vp)) :=
  query (spec := sha2RoleSpec vp) (.hmsg r s rest)

variable (vp) in
/-- An `inner` query. -/
@[expose] noncomputable def innerQuery (k o : Bytes vp.params.n) (msg : List Byte) :
    OracleComp (unifSpec + sha2RoleSpec vp) (Bytes (sha2Dl vp)) :=
  query (spec := sha2RoleSpec vp) (.inner k o msg)

variable (vp) in
/-- An `outer` query. -/
@[expose] noncomputable def outerQuery (k : Bytes vp.params.n) (e : Bytes (sha2Dl vp)) :
    OracleComp (unifSpec + sha2RoleSpec vp) (Bytes vp.params.n) :=
  query (spec := sha2RoleSpec vp) (.outer k e)

variable (vp) in
/-- `H_msg` over the roles: the `hmsg` query for the digest, then the `hmsg` queries of MGF1 at
its answer. -/
@[expose] noncomputable def sha2RoleHmsg (r s root : Bytes vp.params.n) (msg : List Byte) :
    OracleComp (unifSpec + sha2RoleSpec vp) (Bytes vp.params.m) := do
  let d ← hmsgQuery vp r s (root.toList ++ msg)
  let bs ← (List.range (sha2MgfBlocks vp)).mapM fun c =>
    hmsgQuery vp r s (d.toList ++ mgfCounter c)
  pure (bytesOfList vp.params.m (bs.map Vector.toList).flatten)

variable (vp) in
/-- `PRF_msg` over the roles: the `inner` query, then the `outer` query at its answer. -/
@[expose] noncomputable def sha2RolePrfMsg (k o : Bytes vp.params.n) (msg : List Byte) :
    OracleComp (unifSpec + sha2RoleSpec vp) (Bytes vp.params.n) := do
  let e ← innerQuery vp k o msg
  outerQuery vp k e

variable (vp) in
/-- Each typed query of `romScheme` evaluated over the roles: the tweakable hash by its `thash`
role, `H_msg` by `sha2RoleHmsg`, `PRF_msg` by `sha2RolePrfMsg`. -/
@[expose, simps] noncomputable def sha2RoleHashImpl :
    QueryImpl (hashSpec (sha2Core vp)) (OracleComp (unifSpec + sha2RoleSpec vp)) where
  toFun t :=
    match t with
    | .inl (.thash s k xs) =>
        (query (spec := sha2RoleSpec vp) (.thash s k xs) :
          OracleComp (unifSpec + sha2RoleSpec vp) (Bytes vp.params.n))
    | .inl (.hmsg r s root msg) => sha2RoleHmsg vp r s root msg
    | .inr q => sha2RolePrfMsg vp q.skPrf q.optRand q.msg

variable (vp) in
/-- The evaluation over the roles on the whole interface: uniform draws pass through. -/
@[expose] noncomputable def sha2RoleImpl :
    QueryImpl (unifSpec + hashSpec (sha2Core vp)) (OracleComp (unifSpec + sha2RoleSpec vp)) :=
  QueryImpl.ofLift unifSpec (OracleComp (unifSpec + sha2RoleSpec vp)) + sha2RoleHashImpl vp

variable (vp) in
/-- **SLH-DSA over the role oracles.** -/
@[expose] noncomputable def sha2RoleScheme
    (optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y)
    (pkSeedDist : ProbComp (sha2Core vp).PkSeed) :
    SignatureAlg (OracleComp (unifSpec + sha2RoleSpec vp)) (List Byte)
      (PublicKeyCore (sha2Core vp)) (SecretKeyCore (sha2Core vp))
      (GeneralScheme.SignatureCore vp (sha2Core vp)) :=
  (romScheme (sha2Core vp) (Equiv.refl _) optRand pkSeedDist).map (simulateQ' (sha2RoleImpl vp))

/-- A role query through the encoding is the SHA-2 query at its string, read at the typed
answer. -/
theorem simulateQ_encodeImpl_sha2Encoding_role (hn : vp.params.n ≤ 32) (t : Sha2Role vp) :
    simulateQ ((sha2Encoding vp hn pkSeed).encodeImpl ∘ₛ liftTypedImpl)
        (query (spec := sha2RoleSpec vp) t : OracleComp (unifSpec + sha2RoleSpec vp) _) =
      (fun w => ((sha2Split hn t) w).1) <$> sha2Query (t.encode vp) := by
  rfl

/-- Simulating a list of programs run in turn runs their simulations in turn. -/
theorem simulateQ_list_mapM {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] {α β : Type} (impl : QueryImpl spec m) (l : List α)
    (f : α → OracleComp spec β) :
    simulateQ impl (l.mapM f) = l.mapM fun a => simulateQ impl (f a) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.mapM_cons, ih]

/-- An `hmsg` query through the encoding. -/
theorem simulateQ_encodeImpl_sha2Encoding_hmsgQuery (hn : vp.params.n ≤ 32)
    (r s : Bytes vp.params.n) (rest : List Byte) :
    simulateQ ((sha2Encoding vp hn pkSeed).encodeImpl ∘ₛ liftTypedImpl) (hmsgQuery vp r s rest) =
      prefixBytes (sha2Dl vp) <$> sha2Query (sha2Wide vp, r.toList ++ s.toList ++ rest) :=
  rfl

/-- The MGF1 queries over the roles, encoded, are the MGF1 queries over the SHA-2 oracle. -/
theorem simulateQ_encodeImpl_sha2Encoding_blocks (hn : vp.params.n ≤ 32)
    (r s : Bytes vp.params.n) (d : Bytes (sha2Dl vp)) (l : List ℕ) :
    simulateQ ((sha2Encoding vp hn pkSeed).encodeImpl ∘ₛ liftTypedImpl)
        (l.mapM fun c => hmsgQuery vp r s (d.toList ++ mgfCounter c)) =
      l.mapM fun c => prefixBytes (sha2Dl vp) <$>
        sha2Query (sha2Wide vp, sha2MgfString vp r s d.toList c) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
      rw [List.mapM_cons, List.mapM_cons, simulateQ_bind,
        simulateQ_encodeImpl_sha2Encoding_hmsgQuery, sha2MgfString, List.append_assoc _ d.toList]
      refine bind_congr fun a => ?_
      rw [simulateQ_bind, ih]
      refine bind_congr fun b => ?_
      rw [simulateQ_pure]

/-- `H_msg` over the roles, encoded, is `H_msg` over the SHA-2 oracle. -/
theorem simulateQ_encodeImpl_sha2Encoding_hmsg (hn : vp.params.n ≤ 32)
    (r s root : Bytes vp.params.n) (msg : List Byte) :
    simulateQ ((sha2Encoding vp hn pkSeed).encodeImpl ∘ₛ liftTypedImpl)
        (sha2RoleHmsg vp r s root msg) = sha2HmsgProg vp r s root msg := by
  rw [sha2RoleHmsg, sha2HmsgProg, simulateQ_bind, simulateQ_encodeImpl_sha2Encoding_hmsgQuery,
    sha2HmsgString, List.append_assoc _ root.toList]
  refine bind_congr fun d => ?_
  rw [simulateQ_bind, simulateQ_encodeImpl_sha2Encoding_blocks]
  refine bind_congr fun bs => ?_
  rw [simulateQ_pure]

/-- **Evaluating over the roles and encoding them is `sha2Impl`.** -/
theorem encodeImpl_sha2Encoding_compose_sha2RoleImpl (hn : vp.params.n ≤ 32) :
    ((sha2Encoding vp hn pkSeed).encodeImpl ∘ₛ liftTypedImpl) ∘ₛ sha2RoleImpl vp = sha2Impl vp := by
  ext u : 1
  rcases u with k | ((⟨s, a, xs⟩ | ⟨r, s, root, msg⟩) | q)
  · rfl
  · rfl
  · exact simulateQ_encodeImpl_sha2Encoding_hmsg hn r s root msg
  · simp only [QueryImpl.apply_compose, sha2RoleImpl, sha2Impl, QueryImpl.add_apply_inr,
      sha2RoleHashImpl_apply, sha2HashImpl_apply, sha2PrfMsgProg]
    rfl

/-- The SHA-2 scheme is the scheme over the roles, encoded. -/
theorem sha2RoleScheme_map_encodeImpl (hn : vp.params.n ≤ 32)
    (optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y)
    (pkSeedDist : ProbComp (sha2Core vp).PkSeed) :
    (sha2RoleScheme vp optRand pkSeedDist).map
        (simulateQ' ((sha2Encoding vp hn pkSeed).encodeImpl ∘ₛ liftTypedImpl)) =
      sha2RomScheme vp optRand pkSeedDist := by
  rw [sha2RoleScheme, map_simulateQ'_map_simulateQ', encodeImpl_sha2Encoding_compose_sha2RoleImpl]
  rfl

/-! ## The routed adversary -/

section Routed

variable {optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y}
  {pkSeedDist : ProbComp (sha2Core vp).PkSeed}

variable (vp) in
/-- **The routed adversary.** An adversary against `sha2RomScheme`, which queries the SHA-2 oracle
on tagged byte strings, as an adversary against `sha2RoleScheme` at the same `opt_rand` source and
public-seed distribution: at its public key it reads each raw string by `sha2Classify` at the
public seed, queries the role, and keeps the tail of each answer in a table. -/
@[expose] noncomputable def sha2RouteAdv (hn : vp.params.n ≤ 32)
    (adv : UnforgeableAdversary (sha2RomScheme vp optRand pkSeedDist)) :
    UnforgeableAdversary (sha2RoleScheme vp optRand pkSeedDist) :=
  (adv.mapOracles liftRawImpl (sigAlg' := (sha2RoleScheme vp optRand pkSeedDist).map
      (simulateQ' liftTypedImpl))).route
    (fun pk => (sha2Encoding vp hn pk.pkSeed).tableRouter) ∅

/-- **The budget of the routed adversary.** It makes at most as many role queries as the adversary
makes queries of the SHA-2 oracle, and as many signing queries. -/
theorem romQueryBound_sha2RouteAdv (hn : vp.params.n ≤ 32)
    {adv : UnforgeableAdversary (sha2RomScheme vp optRand pkSeedDist)} {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) : (sha2RouteAdv vp hn adv).RomQueryBound qh qs :=
  RandomOracleEncoding.romQueryBound_route_tableRouter hadv ∅

end Routed

/-! ## The bound at a fixed public seed -/

section Bound

variable {optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y}

/-- The strong advantage against `sha2RomScheme` is the probability that the transcript of its
experiment, run in the random oracle model of the SHA-2 oracle from the empty cache, wins
strongly. -/
theorem sha2StrongAdvantage_eq {pkSeedDist : ProbComp (sha2Core vp).PkSeed}
    (adv : StrongUnforgeableAdversary (sha2RomScheme vp optRand pkSeedDist)) :
    sha2StrongAdvantage vp adv = Pr{let z ← (simulateQ sha2Spec.romImpl
      (unforgeableTranscriptExperiment adv.toUnforgeableAdversary)).run ∅}[
        z.1.strongWins = true] := by
  rw [prEvent_eq_evalDist_decide, sha2StrongAdvantage_def, strongUnforgeableAdvantage,
    ProbCompRuntime.rom_evalDist, ← map_strongWins_unforgeableTranscriptExperiment]
  congr 1
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, bind_pure_comp,
    Bool.decide_eq_true]

/-- **SLH-DSA over the SHA-2 oracle, routed to the roles.** At a fixed public seed, the strong
forging advantage of an adversary against `sha2RomScheme` is at most the probability that, in the
run of `sha2RoleScheme` against the routed adversary in the random oracle model of the roles, the
transcript wins strongly or two distinct cached roles have the same SHA-2 input string
(`RandomOracleEncoding.Clash`). -/
theorem sha2StrongAdvantage_pure_le (hn : vp.params.n ≤ 32) (pkSeed : (sha2Core vp).PkSeed)
    (adv : StrongUnforgeableAdversary (sha2RomScheme vp optRand (pure pkSeed))) :
    sha2StrongAdvantage vp adv ≤
      Pr{let z ← (simulateQ (sha2RoleSpec vp).romImpl (unforgeableTranscriptExperiment
          (sha2RouteAdv vp hn adv.toUnforgeableAdversary))).run ∅}[
        z.1.strongWins = true ∨ (sha2Encoding vp hn pkSeed).Clash z.2] := by
  have hE : ∀ z ∈ support (sha2RoleScheme vp optRand (pure pkSeed)).keygen,
      sha2Encoding vp hn z.1.pkSeed = sha2Encoding vp hn pkSeed := fun z hz => by
    have hz' : z ∈ support (romScheme (sha2Core vp) (Equiv.refl _) optRand (pure pkSeed)).keygen :=
      support_simulateQ_subset (sha2RoleImpl vp) _ (by simpa [sha2RoleScheme] using hz)
    exact congrArg (sha2Encoding vp hn) (pkSeed_eq_of_mem_support_romScheme_keygen _ _ hz')
  have h := fun a : UnforgeableAdversary ((sha2RoleScheme vp optRand (pure pkSeed)).map
      (simulateQ' ((sha2Encoding vp hn pkSeed).encodeImpl ∘ₛ liftTypedImpl))) =>
    RandomOracleEncoding.prEvent_simulateQ_romImpl_run_unforgeableTranscriptExperiment_le
      (sha2Encoding vp hn pkSeed) a
      (Ek := fun pk : PublicKeyCore (sha2Core vp) => sha2Encoding vp hn pk.pkSeed) hE
      (fun o => o.strongWins = true)
  rw [sha2RoleScheme_map_encodeImpl] at h
  rw [sha2StrongAdvantage_eq]
  exact h adv.toUnforgeableAdversary

end Bound

end SLHDSA.Security
