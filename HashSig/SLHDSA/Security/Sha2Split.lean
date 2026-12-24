/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.ByteModel
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Uniform byte strings cut into pieces

A uniform byte string, cut into consecutive pieces of given lengths, is a list of independent
uniform byte strings of those lengths.

## Main statements

* `chopList`: a list cut into consecutive pieces of given lengths.
* `flatten_chopList`: the pieces make up the start of the list.
* `evalDistEq_uniformSample_bytes_append`: a uniform string is two independent uniform strings,
  appended.
* `evalDistEq_list_mapM_uniformSample_bytes`: independent uniform strings of given lengths are
  the pieces of one uniform string.
-/

public section

open OracleComp

namespace SLHDSA.Security

/-- A list cut into consecutive pieces of the given lengths, the last ones short or empty when the
list runs out. -/
@[expose] def chopList {α : Type} : List ℕ → List α → List (List α)
  | [], _ => []
  | l :: ls, w => w.take l :: chopList ls (w.drop l)

@[simp] theorem chopList_nil {α : Type} (w : List α) : chopList [] w = [] := rfl

@[simp] theorem chopList_cons {α : Type} (l : ℕ) (ls : List ℕ) (w : List α) :
    chopList (l :: ls) w = w.take l :: chopList ls (w.drop l) := rfl

/-- The pieces make up the start of the list, as long as their lengths add up to. -/
theorem flatten_chopList {α : Type} : ∀ (ls : List ℕ) (w : List α),
    (chopList ls w).flatten = w.take ls.sum
  | [], w => by simp
  | l :: ls, w => by
      rw [chopList_cons, List.flatten_cons, flatten_chopList ls, List.sum_cons, List.take_add]

/-- The pieces of a list have the lengths given, as long as the list is long enough. -/
theorem length_mem_chopList {α : Type} : ∀ (ls : List ℕ) (w : List α), ls.sum ≤ w.length →
    (chopList ls w).map List.length = ls
  | [], _, _ => rfl
  | l :: ls, w, h => by
      rw [List.sum_cons] at h
      rw [chopList_cons, List.map_cons, length_mem_chopList ls (w.drop l) (by simp; omega)]
      simp; omega

/-- **Appending is a bijection onto the uniform byte strings**: a uniform string of `l + s` bytes
is a uniform string of `l` bytes followed by an independent uniform string of `s` bytes. -/
theorem evalDistEq_uniformSample_bytes_append (l s : ℕ) :
    ($ᵗ (Bytes (l + s)) : ProbComp (Bytes (l + s))) =ᵈ
      (do let a ← $ᵗ (Bytes l); let b ← $ᵗ (Bytes s); pure (a ++ b)) := by
  refine (SampleableType.evalDistEq_uniformSample_pair_of_bijective
    (f := fun (a : Bytes l) (b : Bytes s) => a ++ b) ⟨?_, ?_⟩).symm
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h' := congrArg Vector.toList h
    simp only [Function.uncurry_apply_pair, Vector.toList_append] at h'
    obtain ⟨ha, hb⟩ := List.append_inj h' (by simp)
    exact Prod.ext (Vector.toList_inj.1 ha) (Vector.toList_inj.1 hb)
  · intro u
    refine ⟨(⟨(u.toList.take l).toArray, by simp⟩, ⟨(u.toList.drop l).toArray, by simp⟩),
      ?_⟩
    refine Vector.toList_inj.1 ?_
    simp only [Function.uncurry_apply_pair, Vector.toList_append]
    exact List.take_append_drop l u.toList

/-- **Independent uniform byte strings are the pieces of one uniform string.** Drawing a uniform
string of each length in `ls` gives the pieces, cut at those lengths, of a uniform string whose
length is their sum. -/
theorem evalDistEq_list_mapM_uniformSample_bytes : ∀ (ls : List ℕ) (S : ℕ), ls.sum = S →
    (ls.mapM fun l => Vector.toList <$> ($ᵗ (Bytes l) : ProbComp (Bytes l))) =ᵈ
      (fun v : Bytes S => chopList ls v.toList) <$> ($ᵗ (Bytes S) : ProbComp (Bytes S))
  | [], S, _ => by
      simp only [List.mapM_nil, chopList_nil]
      exact (EvalDistEq.map_const _ _).symm
  | l :: ls, S, hS => by
      subst hS
      rw [List.mapM_cons]
      have hr : ((fun v : Bytes (l + ls.sum) => chopList (l :: ls) v.toList) <$>
          (do let a ← $ᵗ (Bytes l); let b ← $ᵗ (Bytes ls.sum); pure (a ++ b))) =
          ($ᵗ (Bytes l) >>= fun a => $ᵗ (Bytes ls.sum) >>= fun b =>
            pure (a.toList :: chopList ls b.toList)) := by
        simp only [map_bind, map_pure, chopList_cons, Vector.toList_append]
        refine bind_congr fun a => bind_congr fun b => ?_
        rw [List.take_left' Vector.length_toList, List.drop_left' Vector.length_toList]
      refine EvalDistEq.trans ?_ ((evalDistEq_uniformSample_bytes_append l ls.sum).symm.map
        (fun v : Bytes (l + ls.sum) => chopList (l :: ls) v.toList))
      erw [hr]
      simp only [bind_map_left]
      refine EvalDistEq.bind_congr (EvalDistEq.refl _) fun a => ?_
      refine (EvalDistEq.bind_congr (evalDistEq_list_mapM_uniformSample_bytes ls _ rfl)
        fun _ => EvalDistEq.refl _).trans ?_
      rw [bind_map_left]

end SLHDSA.Security
