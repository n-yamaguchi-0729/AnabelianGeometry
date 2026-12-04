/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Kummer.BoundaryResidueCardinality
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Realizing residue vectors by lists of horizontal point differences -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace JacobianVarieties.Kummer

/-- Sum-zero residue data can be lifted to a balanced list of horizontal
point differences, using one specified marked point as the denominator. -/
theorem exists_pointDifferenceList_of_sum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (n : ℕ+) (a : ι → ZMod (n : ℕ)) (ha : ∑ j, a j = 0) :
    ∃ l : List (ι × ι), ∀ i : ι,
      (((l.map (fun p =>
        (if p.1 = i then (1 : ℤ) else 0) - (if p.2 = i then 1 else 0))).sum : ℤ) :
          ZMod (n : ℕ)) = a i := by
  classical
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let p (j : ι) : List (ι × ι) := List.replicate (a j).val (j, i₀)
  let l := Finset.univ.toList.flatMap p
  refine ⟨l, fun i => ?_⟩
  let d (pair : ι × ι) : ℤ :=
    (if pair.1 = i then 1 else 0) - (if pair.2 = i then 1 else 0)
  have hlist (s : List ι) :
      (((s.flatMap p).map d).sum : ℤ) =
        (s.map (fun j => ((a j).val : ℤ) * d (j, i₀))).sum := by
    induction s with
    | nil => exact rfl
    | cons j s ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih,
        List.map_cons, List.sum_cons]
      change ((List.replicate (a j).val (j, i₀)).map d).sum + _ = _
      rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  change ((l.map d).sum : ZMod (n : ℕ)) = a i
  dsimp only [l]
  rw [hlist, Finset.sum_map_toList]
  simp only [d, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
  calc
    _ = (∑ j, if j = i then a j else 0) - (∑ j, a j) * (if i₀ = i then 1 else 0) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_sub]
      by_cases h : j = i
      · simp only [ite_eq_left h, mul_one]
      · simp only [ite_eq_right h, mul_zero]
    _ = a i := by
      rw [ha, zero_mul, sub_zero, Finset.sum_eq_single i]
      · rw [ite_eq_left rfl]
      · intro j _ hj
        rw [ite_eq_right hj]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim

end JacobianVarieties.Kummer
