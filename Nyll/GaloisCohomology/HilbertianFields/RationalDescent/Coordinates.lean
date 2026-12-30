/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.RationalDescent.PolynomialValues
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Descent of rational functions with ground-field values

A linear functional on the extension, applied to the coefficients,
commutes with evaluation at ground-field points. If a rational function
takes ground-field values on a dense open set, applying the functional
to both numerator and denominator leaves the fraction unchanged,
provided that its denominator stays nonzero.
-/

@[expose] public section

namespace HilbertianFields.RationalDescent

open MvPolynomial

variable {F L ι : Type*} [Field F] [Field L] [Algebra F L]

/-- Projecting the values of a polynomial at ground-field points by a linear
functional produces a polynomial over the ground field. -/
theorem exists_coordinate (φ : L →ₗ[F] F) (P : MvPolynomial ι L) :
    ∃ A : MvPolynomial ι F, ∀ t : ι → F, eval t A = φ (eval (algebraMap F L ∘ t) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨C (φ a), fun t ↦ by rw [eval_C, eval_C]⟩
  | add P Q hp hq =>
    obtain ⟨A, hA⟩ := hp
    obtain ⟨B, hB⟩ := hq
    refine ⟨A + B, fun t ↦ ?_⟩
    rw [map_add, map_add, map_add, hA, hB]
  | mul_X P i hp =>
    obtain ⟨A, hA⟩ := hp
    refine ⟨A * X i, fun t ↦ ?_⟩
    rw [map_mul, eval_X, map_mul, eval_X, Function.comp_apply, hA,
      mul_comm _ (algebraMap F L (t i)), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- A rational function with ground-field values on a nonempty principal
open set has a fraction representation over the ground field. -/
theorem exists_ground_fraction [Infinite F] {P Q : MvPolynomial ι L} (hQ : Q ≠ 0)
    (h : OnOpen L fun t : ι → F ↦ ∃ c : F,
      eval (algebraMap F L ∘ t) P = algebraMap F L c * eval (algebraMap F L ∘ t) Q) :
    ∃ A B : MvPolynomial ι F, map (algebraMap F L) B ≠ 0 ∧
      P * map (algebraMap F L) B = map (algebraMap F L) A * Q := by
  obtain ⟨t₀, ht₀⟩ := (OnOpen.ne_zero (F := F) hQ).exists_point
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero F ht₀
  obtain ⟨A, hA⟩ := exists_coordinate φ P
  obtain ⟨B, hB⟩ := exists_coordinate φ Q
  refine ⟨A, B, ?_, ?_⟩
  · intro hz
    apply hφ
    rw [← hB]
    apply (algebraMap F L).injective
    rw [map_zero, ← eval_ground, hz, map_zero]
  · apply OnOpen.polynomial_eq (F := F)
    apply h.mono
    rintro t ⟨c, hc⟩
    have he : φ (eval (algebraMap F L ∘ t) P) = c * φ (eval (algebraMap F L ∘ t) Q) := by
      rw [hc, ← Algebra.smul_def, map_smul, smul_eq_mul]
    rw [map_mul, map_mul, eval_ground, eval_ground, hA, hB, he, hc, map_mul, mul_right_comm]

end HilbertianFields.RationalDescent
