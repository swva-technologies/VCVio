/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2DeferRun

/-!
# The potential of the deferred SHA-2 world

The hazards of the deferred world fire only when a fresh digest of the role oracle lands in a set
of strings or digests already present, or begins with the public root. This module counts what is
present (`sha2Cnt`: answers of the role oracle at `hmsg`, inner and outer strings; `sha2HCnt`: at
`hmsg` strings), defines the potential `sha2Pot`, and bounds the chance that a fresh digest lands
in a set of at most `2 · sha2Cnt + 1` values.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}

/-! ## Facts about strings -/

/-- An MGF1 counter is four bytes. -/
theorem length_mgfCounter (c : ℕ) : (mgfCounter c).length = 4 := by
  simp [mgfCounter, VCVio.Algorithms.Sha2.u32be]

/-- The digest string determines the input of `H_msg`. -/
theorem sha2DigRole_injective : Function.Injective (sha2DigRole vp) := by
  rintro ⟨r, s, t, m⟩ ⟨r', s', t', m'⟩ h
  simp only [sha2DigRole, Sha2Role.hmsg.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  have ht : t.toList = t'.toList :=
    List.append_inj_left h (by simp)
  obtain rfl := Vector.toList_inj.1 ht
  obtain rfl := List.append_cancel_left h
  rfl

/-- The digest string of an input is at least `n` bytes after the seed. -/
theorem le_length_of_sha2DigRole {x : Sha2HmsgIn vp} {r s : Bytes vp.params.n} {rest : List Byte}
    (h : sha2DigRole vp x = .hmsg r s rest) : vp.params.n ≤ rest.length := by
  simp only [sha2DigRole, Sha2Role.hmsg.injEq] at h
  obtain ⟨-, -, rfl⟩ := h
  simp

/-- The block parser reads the MGF1 string of a block at a digest as some block at that
digest. -/
theorem sha2BlockParse_isSome {d : Bytes (sha2Dl vp)} {c : ℕ} (hc : c < sha2MgfBlocks vp) :
    ∃ c', sha2BlockParse vp (d.toList ++ mgfCounter c) = some (d, c') := by
  unfold sha2BlockParse
  have hl : (d.toList ++ mgfCounter c).length = sha2Dl vp + 4 := by
    simp [length_mgfCounter]
  simp only [hl, ↓reduceIte]
  have hdrop : (d.toList ++ mgfCounter c).drop (sha2Dl vp) = mgfCounter c :=
    List.drop_left' (by simp)
  obtain ⟨c', hc'⟩ : ∃ c', (List.range (sha2MgfBlocks vp)).find?
      (fun c' => decide ((d.toList ++ mgfCounter c).drop (sha2Dl vp) = mgfCounter c')) =
        some c' := by
    rcases h : (List.range (sha2MgfBlocks vp)).find?
      (fun c' => decide ((d.toList ++ mgfCounter c).drop (sha2Dl vp) = mgfCounter c')) with
      _ | c'
    · exact absurd (List.find?_eq_none.1 h c (List.mem_range.2 hc)) (by simp [hdrop])
    · exact ⟨c', rfl⟩
  refine ⟨c', ?_⟩
  rw [hc', Option.map_some]
  congr 2
  rw [bytesOfList_append_of_length_eq (by simp), bytesOfList_toList]

/-- The simulator routes the MGF1 string of a block at a recorded digest. -/
theorem blockRoute_ne_none {st : Sha2SimState vp} {r s : Bytes vp.params.n}
    {d : Bytes (sha2Dl vp)} {c : ℕ} (hc : c < sha2MgfBlocks vp) (hd : (st.revH (r, s, d)).isSome) :
    Sha2SimState.blockRoute vp st r s (d.toList ++ mgfCounter c) ≠ none := by
  obtain ⟨c', hc'⟩ := sha2BlockParse_isSome (vp := vp) (d := d) hc
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hd
  simp [Sha2SimState.blockRoute, hc', hx]

/-! ## Several new sources -/

/-- New sources that agree with each other and with every old source keep a good state good. -/
theorem not_sha2Bad_of_src_sub {p p' : Sha2SimState vp × (sha2ExtSpec vp).QueryCache}
    (N : (j : Sha2Role vp) → (sha2RoleSpec vp).Range j → Prop)
    (h : ∀ j v, Sha2Src p' j v → Sha2Src p j v ∨ N j v) (hb : ¬sha2Bad p)
    (hold : ∀ j v v', N j v → Sha2Src p j v' → v = v')
    (hnew : ∀ j v v', N j v → N j v' → v = v') : ¬sha2Bad p' := by
  rintro ⟨j, v, v', hv, hv', hne⟩
  rcases h j v hv with hv | hv <;> rcases h j v' hv' with hv' | hv'
  · exact hb ⟨j, v, v', hv, hv', hne⟩
  · exact hne (hold j v' v hv' hv).symm
  · exact hne (hold j v v' hv hv')
  · exact hne (hnew j v v' hv hv')

/-! ## The counts and the potential -/

variable (vp) in
/-- The roles the potential counts: `hmsg`, inner and outer strings. -/
@[expose] def Sha2Role.Counted : Sha2Role vp → Prop
  | .hmsg .. => True
  | .inner .. => True
  | .outer .. => True
  | _ => False

variable (vp) in
/-- The `hmsg` roles. -/
@[expose] def Sha2Role.IsHmsg : Sha2Role vp → Prop
  | .hmsg .. => True
  | _ => False

/-- The counted roles at which the role oracle holds an answer. -/
@[expose] def sha2CntSet (E : (sha2ExtSpec vp).QueryCache) : Set (Sha2Role vp) :=
  {j | Sha2Role.Counted vp j ∧ (E (.inl j)).isSome}

/-- The `hmsg` roles at which the role oracle holds an answer. -/
@[expose] def sha2HCntSet (E : (sha2ExtSpec vp).QueryCache) : Set (Sha2Role vp) :=
  {j | Sha2Role.IsHmsg vp j ∧ (E (.inl j)).isSome}

/-- The number of answers of the role oracle at `hmsg`, inner and outer strings. -/
@[expose] noncomputable def sha2Cnt (E : (sha2ExtSpec vp).QueryCache) : ℝ≥0∞ :=
  ((sha2CntSet E).encard : ℝ≥0∞)

/-- The number of answers of the role oracle at `hmsg` strings. -/
@[expose] noncomputable def sha2HCnt (E : (sha2ExtSpec vp).QueryCache) : ℝ≥0∞ :=
  ((sha2HCntSet E).encard : ℝ≥0∞)

/-- **The potential**: the square of the count over the number of digests, plus the `hmsg` count
over the number of `n`-byte strings. -/
@[expose] noncomputable def sha2Pot (E : (sha2ExtSpec vp).QueryCache) : ℝ≥0∞ :=
  sha2Cnt E ^ 2 * (Nat.card (Bytes (sha2Dl vp)) : ℝ≥0∞)⁻¹ +
    sha2HCnt E * (Nat.card (Bytes vp.params.n) : ℝ≥0∞)⁻¹

theorem sha2Cnt_mono {E E' : (sha2ExtSpec vp).QueryCache} (h : E ≤ E') :
    sha2Cnt E ≤ sha2Cnt E' := by
  refine ENat.toENNReal_le.2 (Set.encard_le_encard fun j hj => ⟨hj.1, ?_⟩)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hj.2
  rw [h hv]
  rfl

theorem sha2HCnt_mono {E E' : (sha2ExtSpec vp).QueryCache} (h : E ≤ E') :
    sha2HCnt E ≤ sha2HCnt E' := by
  refine ENat.toENNReal_le.2 (Set.encard_le_encard fun j hj => ⟨hj.1, ?_⟩)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hj.2
  rw [h hv]
  rfl

/-- **The potential does not drop** as the cache grows. -/
theorem sha2Pot_mono {E E' : (sha2ExtSpec vp).QueryCache} (h : E ≤ E') :
    sha2Pot E ≤ sha2Pot E' := by
  unfold sha2Pot
  gcongr
  · exact sha2Cnt_mono h
  · exact sha2HCnt_mono h

/-- A new answer at a role the counts skip leaves them unchanged. -/
theorem sha2CntSet_cacheQuery_of_ne {E : (sha2ExtSpec vp).QueryCache} {t : (sha2ExtSpec vp).Domain}
    (u : (sha2ExtSpec vp).Range t) (ht : ∀ j, Sha2Role.Counted vp j → t ≠ .inl j) :
    sha2CntSet (E.cacheQuery t u) = sha2CntSet E := by
  ext j
  simp only [sha2CntSet, Set.mem_ofPred_eq]
  refine and_congr_right fun hj => ?_
  rw [QueryCache.cacheQuery_of_ne _ _ (ht j hj).symm]

/-- A new answer at a counted role adds it to the counted roles. -/
theorem sha2CntSet_cacheQuery {E : (sha2ExtSpec vp).QueryCache} {j₀ : Sha2Role vp}
    (u : (sha2RoleSpec vp).Range j₀) (hj : Sha2Role.Counted vp j₀) :
    sha2CntSet (E.cacheQuery (.inl j₀) u) = insert j₀ (sha2CntSet E) := by
  ext j
  simp only [sha2CntSet, Set.mem_ofPred_eq, Set.mem_insert_iff]
  by_cases h : j = j₀
  · subst h
    simp [hj, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using h)]
    simp [h]

/-- A new answer at an `hmsg` role adds it to the `hmsg` roles. -/
theorem sha2HCntSet_cacheQuery {E : (sha2ExtSpec vp).QueryCache} {j₀ : Sha2Role vp}
    (u : (sha2RoleSpec vp).Range j₀) (hj : Sha2Role.IsHmsg vp j₀) :
    sha2HCntSet (E.cacheQuery (.inl j₀) u) = insert j₀ (sha2HCntSet E) := by
  ext j
  simp only [sha2HCntSet, Set.mem_ofPred_eq, Set.mem_insert_iff]
  by_cases h : j = j₀
  · subst h
    simp [hj, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using h)]
    simp [h]

/-- A new answer at a counted role not held raises the count by one. -/
theorem sha2Cnt_cacheQuery {E : (sha2ExtSpec vp).QueryCache} {j₀ : Sha2Role vp}
    (u : (sha2RoleSpec vp).Range j₀) (hj : Sha2Role.Counted vp j₀) (h₀ : E (.inl j₀) = none) :
    sha2Cnt (E.cacheQuery (.inl j₀) u) = sha2Cnt E + 1 := by
  unfold sha2Cnt
  rw [sha2CntSet_cacheQuery u hj, Set.encard_insert_of_notMem (by simp [sha2CntSet, h₀]),
    ENat.toENNReal_add, ENat.toENNReal_one]

/-- A new answer at an `hmsg` role not held raises the `hmsg` count by one. -/
theorem sha2HCnt_cacheQuery {E : (sha2ExtSpec vp).QueryCache} {j₀ : Sha2Role vp}
    (u : (sha2RoleSpec vp).Range j₀) (hj : Sha2Role.IsHmsg vp j₀) (h₀ : E (.inl j₀) = none) :
    sha2HCnt (E.cacheQuery (.inl j₀) u) = sha2HCnt E + 1 := by
  unfold sha2HCnt
  rw [sha2HCntSet_cacheQuery u hj, Set.encard_insert_of_notMem (by simp [sha2HCntSet, h₀]),
    ENat.toENNReal_add, ENat.toENNReal_one]

/-- A new answer at a role the `hmsg` count skips leaves it unchanged. -/
theorem sha2HCnt_cacheQuery_of_not {E : (sha2ExtSpec vp).QueryCache} {j₀ : Sha2Role vp}
    (u : (sha2RoleSpec vp).Range j₀) (hj : ¬Sha2Role.IsHmsg vp j₀) :
    sha2HCnt (E.cacheQuery (.inl j₀) u) = sha2HCnt E := by
  unfold sha2HCnt
  congr 2
  ext j
  simp only [sha2HCntSet, Set.mem_ofPred_eq]
  refine and_congr_right fun hj' => ?_
  rw [QueryCache.cacheQuery_of_ne _ _ (by rintro ⟨⟩; exact hj hj')]

/-- The weight of a fresh digest at an `hmsg` string: `(2 · count + 1)` digests, plus one prefix. -/
@[expose] noncomputable def sha2HmsgWeight (E : (sha2ExtSpec vp).QueryCache) : ℝ≥0∞ :=
  (2 * sha2Cnt E + 1) * (Nat.card (Bytes (sha2Dl vp)) : ℝ≥0∞)⁻¹ +
    (Nat.card (Bytes vp.params.n) : ℝ≥0∞)⁻¹

/-- The weight of a fresh digest at an inner string: `(2 · count + 1)` digests. -/
@[expose] noncomputable def sha2InnerWeight (E : (sha2ExtSpec vp).QueryCache) : ℝ≥0∞ :=
  (2 * sha2Cnt E + 1) * (Nat.card (Bytes (sha2Dl vp)) : ℝ≥0∞)⁻¹

/-- A fresh answer at an `hmsg` string pays its weight into the potential. -/
theorem sha2Pot_cacheQuery_hmsg {E : (sha2ExtSpec vp).QueryCache} {r s : Bytes vp.params.n}
    {rest : List Byte} (u : Bytes (sha2Dl vp)) (h₀ : E (.inl (.hmsg r s rest)) = none) :
    sha2HmsgWeight E + sha2Pot E ≤ sha2Pot (E.cacheQuery (.inl (.hmsg r s rest)) u) := by
  unfold sha2Pot sha2HmsgWeight
  rw [sha2Cnt_cacheQuery (j₀ := .hmsg r s rest) u trivial h₀,
    sha2HCnt_cacheQuery (j₀ := .hmsg r s rest) u trivial h₀]
  apply le_of_eq
  ring

/-- A fresh answer at an inner or outer string pays the inner weight into the potential. -/
theorem sha2Pot_cacheQuery_of_counted {E : (sha2ExtSpec vp).QueryCache} {j₀ : Sha2Role vp}
    (u : (sha2RoleSpec vp).Range j₀) (hj : Sha2Role.Counted vp j₀) (hh : ¬Sha2Role.IsHmsg vp j₀)
    (h₀ : E (.inl j₀) = none) :
    sha2InnerWeight E + sha2Pot E ≤ sha2Pot (E.cacheQuery (.inl j₀) u) := by
  unfold sha2Pot sha2InnerWeight
  rw [sha2Cnt_cacheQuery u hj h₀, sha2HCnt_cacheQuery_of_not u hh]
  apply le_of_eq
  ring

/-! ## Landing in a small set -/

/-- A uniform sample lands in a set with at most its cardinality's share of the mass. -/
theorem prEvent_uniformSample_mem_le_encard {α : Type} [SampleableType α] (S : Set α) :
    Pr{let u ← $ᵗ α}[u ∈ S] ≤ (S.encard : ℝ≥0∞) / Nat.card α := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  exact SampleableType.evalDist_uniformSample_le_encard_div S

/-- A uniform sample lands in two images of a set and one more point with probability at most
`(2 · |A| + 1) / |α|`. -/
theorem prEvent_uniformSample_mem_image_union_le {α β : Type} [SampleableType α] (A : Set β)
    (f g : β → α) (a : α) (P : α → Prop) (hP : ∀ u, P u → u ∈ f '' A ∨ u ∈ g '' A ∨ u = a) :
    Pr{let u ← $ᵗ α}[P u] ≤ (2 * (A.encard : ℝ≥0∞) + 1) / Nat.card α := by
  refine (prEvent_mono_of_support _ _ (· ∈ f '' A ∪ g '' A ∪ {a}) fun u _ hu => ?_).trans
    ((prEvent_uniformSample_mem_le_encard _).trans ?_)
  · rcases hP u hu with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · gcongr
    calc ((f '' A ∪ g '' A ∪ {a}).encard : ℝ≥0∞)
        ≤ ((f '' A).encard + (g '' A).encard + ({a} : Set α).encard : ℕ∞) := by
          refine ENat.toENNReal_le.2 ((Set.encard_union_le _ _).trans ?_)
          gcongr
          exact Set.encard_union_le _ _
      _ ≤ 2 * (A.encard : ℝ≥0∞) + 1 := by
          rw [Set.encard_singleton]
          push_cast
          rw [two_mul]
          gcongr <;> exact Set.encard_image_le _ _

end SLHDSA.Security
