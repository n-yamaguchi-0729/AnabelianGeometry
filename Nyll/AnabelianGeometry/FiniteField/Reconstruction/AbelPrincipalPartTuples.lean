/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPrincipalParts

/-! # Principal parts on tuples with repeated points -/

public section

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F I J : Type*} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K] {W : Divisor K F} {w : Place K F → K}

theorem weighted_sum_eq_linearCombination (w : Place K F → K) (α : LSpace W)
    (u : Place K F →₀ K) :
    (∑ P ∈ u.support, w P * u P * evalAtPoint W P α) =
      Finsupp.linearCombination K (fun P => w P * evalAtPoint W P α) u := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [smul_eq_mul, mul_comm (w P) (u P), mul_assoc]

theorem weighted_sum_single [Fintype I] (w : Place K F → K) (α : LSpace W)
    (P : I → Place K F) (v : I → K) :
    Finsupp.linearCombination K (fun R => w R * evalAtPoint W R α)
      (∑ i, Finsupp.single (P i) (v i)) =
      ∑ i, w (P i) * v i * evalAtPoint W (P i) α := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.linearCombination_single, smul_eq_mul, mul_comm (w (P i)) (v i), mul_assoc]

/-- The two moving divisors need not be disjoint and their points need
not be distinct. The local coefficients combine additively at coincident points. -/
theorem principal_parts_tuple_iff [Fintype I] [Fintype J]
    (h : ∀ u : Place K F →₀ K,
      (∃ r : F, ∀ R : Place K F,
        r - algebraMap K F (u R) / R.uniformizer ∈ R.toValuationSubring) ↔
      ∀ α : LSpace W, (∑ R ∈ u.support, w R * u R * evalAtPoint W R α) = 0)
    (P : I → Place K F) (Q : J → Place K F) (a : I → K) (b : J → K) :
    let u := (∑ i, Finsupp.single (P i) (a i)) - ∑ j, Finsupp.single (Q j) (b j)
    (∃ r : F, ∀ R : Place K F,
      r - algebraMap K F (u R) / R.uniformizer ∈ R.toValuationSubring) ↔
    ∀ α : LSpace W, (∑ i, w (P i) * a i * evalAtPoint W (P i) α) =
      ∑ j, w (Q j) * b j * evalAtPoint W (Q j) α := by
  intro u
  refine (h u).trans (forall_congr' fun α => ?_)
  rw [weighted_sum_eq_linearCombination]
  unfold u
  rw [map_sub, weighted_sum_single, weighted_sum_single, sub_eq_zero]

end AlgebraicCurve.Divisor
