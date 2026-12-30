/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.RationalDescent.PolynomialValues
public import Mathlib.FieldTheory.Separable

/-!
# Simple roots under specialization

A Bézout identity for the minimal polynomial and its derivative gives an
inverse of the derivative at the root. Specializing this inverse as well
as the root keeps the derivative nonzero.
-/

@[expose] public section

namespace HilbertianFields.RationalDescent

open Polynomial

variable {F L E ι : Type*} [Field F] [Field L] [Field E] [Algebra F L]

/-- A simple root of a ground-field polynomial is separable, regardless
of the other roots of the polynomial. -/
theorem isSeparable_of_simple_root {a : L} {P : Polynomial F}
    (ha : aeval a P = 0) (hd : aeval a (derivative P) ≠ 0) :
    IsSeparable F a := by
  have hP : P ≠ 0 := by
    intro he
    apply hd
    rw [he, map_zero, map_zero]
  have hi : IsAlgebraic F a := ⟨P, hP, ha⟩
  apply (separable_iff_derivative_ne_zero (minpoly.irreducible hi.isIntegral)).mpr
  intro he
  obtain ⟨Q, hQ⟩ := minpoly.dvd F a ha
  apply hd
  rw [hQ, derivative_mul, he, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

variable [Algebra F E] [Algebra L E] [IsScalarTower F L E]
  {x : ι → E} {b : E} {w : (ι → F) → L}

/-- A rational function separable over the ground rational function field
has separable values on a nonempty principal open set. -/
theorem specialize_separable (hx : AlgebraicIndependent L x)
    (hb : OnOpen L fun t : ι → F ↦ Specializes x (algebraMap F L ∘ t) b (w t))
    (hs : IsSeparable (IntermediateField.adjoin F (Set.range x)) b) :
    OnOpen L fun t ↦ IsSeparable F (w t) := by
  let P := minpoly (IntermediateField.adjoin F (Set.range x)) b
  have hp : aeval b P = 0 := minpoly.aeval _ _
  obtain ⟨A, B, hAB⟩ := (separable_def' P).mp hs
  have hinv : aeval b B * aeval b (derivative P) = 1 := by
    have he := congrArg (aeval b) hAB
    rw [map_add, map_mul, map_mul, hp, mul_zero, zero_add, map_one] at he
    exact he
  apply ((specialize_polynomial hb P).and (specialize_polynomial hb B)).mono
  rintro t ⟨⟨Q, hQ, hQ'⟩, ⟨D, hD, _⟩⟩
  rw [hp] at hQ
  apply isSeparable_of_simple_root (hQ.eq_zero hx)
  have hunit := hD.mul hQ'
  rw [hinv] at hunit
  intro hz
  have he := hunit.eq_one hx
  rw [hz, mul_zero] at he
  exact zero_ne_one he

end HilbertianFields.RationalDescent
