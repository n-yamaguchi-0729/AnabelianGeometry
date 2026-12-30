/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Growth
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Root bounds with respect to a natural-valued absolute value

For each fixed grid index, roots of a monic family have growth bounded
by a power of the spacing. We estimate the leading term directly.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

open Polynomial

variable {ι : Type} {R : Type*} [CommRing R]
variable [Nontrivial R] (v : AbsoluteValue R ℕ)

/-- A monic polynomial bounds the absolute values of its roots by the
sum of the absolute values of its lower coefficients. -/
theorem height_root_le_sum {f : R[X]} (hf : f.Monic) {y : R} (hy : f.eval y = 0) :
    v y ≤ ∑ i ∈ Finset.range f.natDegree, v (f.coeff i) := by
  by_cases hy₀ : y = 0
  · rw [hy₀, map_zero]
    exact Nat.zero_le _
  rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree, hf.leadingCoeff, one_mul] at hy
  have hy' := congrArg v (eq_neg_of_add_eq_zero_left hy)
  rw [height_neg, map_pow] at hy'
  have h₁ := v.pos hy₀
  cases hd : f.natDegree with
  | zero =>
    rw [hd, Finset.range_zero, Finset.sum_empty, pow_zero, zero_add] at hy
    exact (one_ne_zero hy).elim
  | succ d =>
    rw [hd, pow_succ'] at hy'
    apply Nat.le_of_mul_le_mul_right _ (pow_pos h₁ d)
    rw [← hy', Finset.sum_mul]
    apply (height_sum_le v ..).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [map_mul, map_pow]
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right h₁ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

/-- A uniform exponent controls roots of a monic family on every
affine grid with a given origin. -/
theorem exists_grid_root_bound {F : Polynomial (MvPolynomial ι R)} (hF : F.Monic)
    (c : ι → R) :
    ∃ D : ℕ, ∀ n : ι → R, ∃ A : ℕ, ∀ t : R, t ≠ 0 → ∀ y : R,
      (fibre F (latticePoint c t n)).eval y = 0 → v y ≤ A * v t ^ D := by
  obtain ⟨D, hD⟩ := exists_sum_grid_growth v (Finset.range F.natDegree) F.coeff c
  refine ⟨D, fun n ↦ ?_⟩
  obtain ⟨A, h⟩ := hD n
  refine ⟨A, fun t ht y hy ↦ ?_⟩
  unfold fibre at hy
  apply (height_root_le_sum v (hF.map _) hy).trans
  simpa only [hF.natDegree_map, coeff_map] using h t ht

end HilbertianFields.IntegralSpecialization
