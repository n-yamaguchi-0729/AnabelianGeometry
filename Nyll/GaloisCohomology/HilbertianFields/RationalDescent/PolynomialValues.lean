/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.RationalDescent.Fractions
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Specializing a polynomial and its derivative

We specialize each coefficient of a polynomial over the ground rational
function field. A polynomial and its derivative then specialize together,
so simple roots can be detected after specialization.
-/

@[expose] public section

namespace HilbertianFields.RationalDescent

variable {F L E ι : Type*} [Field F] [Field L] [Field E]
  [Algebra F L] [Algebra F E] [Algebra L E] [IsScalarTower F L E]
  {x : ι → E}

section

open MvPolynomial

/-- Extending coefficients commutes with evaluation at a ground-field point. -/
theorem eval_ground (P : MvPolynomial ι F) (t : ι → F) :
    eval (algebraMap F L ∘ t) (map (algebraMap F L) P) = algebraMap F L (eval t P) := by
  rw [eval_map, eval₂_comp]

/-- A ground rational function specializes generically to ground-field values. -/
theorem specialize_coefficient (c : IntermediateField.adjoin F (Set.range x)) :
    OnOpen L fun t : ι → F ↦ ∃ d : F,
      Specializes x (algebraMap F L ∘ t) c.val (algebraMap F L d) := by
  obtain ⟨P, Q, hQ, hc⟩ := exists_fraction c.property
  have hQ' : map (algebraMap F L) Q ≠ 0 := by
    intro h
    apply hQ
    rw [← aeval_map_algebraMap L, h, map_zero]
  apply (OnOpen.ne_zero hQ').mono
  intro t ht
  refine ⟨eval t P / eval t Q, map (algebraMap F L) P, map (algebraMap F L) Q, ht, ?_, ?_⟩
  · rw [aeval_map_algebraMap, aeval_map_algebraMap, hc]
  · rw [eval_ground] at ht
    rw [eval_ground, eval_ground, map_div₀, div_mul_cancel₀ _ ht]

end

open Polynomial

variable {b : E} {w : (ι → F) → L}

/-- Given generic specializations of an element, the values of any polynomial
and its derivative at that element specialize simultaneously. -/
theorem specialize_polynomial
    (hb : OnOpen L fun t : ι → F ↦ Specializes x (algebraMap F L ∘ t) b (w t))
    (P : Polynomial (IntermediateField.adjoin F (Set.range x))) :
    OnOpen L fun t : ι → F ↦ ∃ Q : Polynomial F,
      Specializes x (algebraMap F L ∘ t) (aeval b P) (aeval (w t) Q) ∧
      Specializes x (algebraMap F L ∘ t)
        (aeval b (derivative P)) (aeval (w t) (derivative Q)) := by
  induction P using Polynomial.induction_on with
  | C c =>
    apply (specialize_coefficient c).mono
    rintro t ⟨d, hd⟩
    refine ⟨C d, ?_, ?_⟩
    · rw [aeval_C, aeval_C]
      exact hd
    · rw [derivative_C, derivative_C, map_zero, map_zero]
      exact Specializes.zero
  | add P R hp hr =>
    apply (hp.and hr).mono
    rintro t ⟨⟨Q, hQ, hQ'⟩, ⟨S, hS, hS'⟩⟩
    refine ⟨Q + S, ?_, ?_⟩
    · rw [map_add, map_add]
      exact hQ.add hS
    · rw [derivative_add, derivative_add, map_add, map_add]
      exact hQ'.add hS'
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc]
    apply (ih.and hb).mono
    rintro t ⟨⟨Q, hQ, hQ'⟩, ht⟩
    refine ⟨Q * X, ?_, ?_⟩
    · simpa only [map_mul, aeval_X] using hQ.mul ht
    · simpa only [derivative_mul, derivative_X, mul_one, map_add, map_mul, aeval_X] using
        (hQ'.mul ht).add hQ

end HilbertianFields.RationalDescent
