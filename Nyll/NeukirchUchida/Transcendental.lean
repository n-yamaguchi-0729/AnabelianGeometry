/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.AlgebraicCoordinate

/-!
# Using a prescribed transcendental element as a coordinate
-/

public section

namespace Nyll.NeukirchUchida

open IntermediateField

/-- Extend `x` to a transcendence basis and absorb all other coordinates into the
coefficient field. This gives a finite extension of a rational function field
in which the indeterminate maps to `x`. -/
theorem exists_curve_parameter {R K : Type*} [Field R] [Field K] [Algebra R K]
    [Algebra.EssFiniteType R K] {x : K} (hx : Transcendental R x) :
    ∃ k : IntermediateField R K, Algebra.EssFiniteType R k ∧
      Algebra.trdeg R k + 1 = Algebra.trdeg R K ∧
      ∃ _ : Algebra (RatFunc k) K, IsScalarTower k (RatFunc k) K ∧
        FiniteDimensional (RatFunc k) K ∧ algebraMap (RatFunc k) K RatFunc.X = x := by
  obtain ⟨k, hk, hd, a, ht, ha, he⟩ := AlgebraicCurve.exists_algebraic_coordinate hx
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.of_comp R k K
  have : Algebra.EssFiniteType (RatFunc k) K := Algebra.EssFiniteType.of_comp k (RatFunc k) K
  exact ⟨k, hk, hd, a, ht, Algebra.finite_of_essFiniteType_of_isAlgebraic, he⟩

/-- A transcendental element is a coordinate in a finite extension of a rational function field. -/
theorem exists_ratFunc_algebra {R K : Type*} [Field R] [Field K] [Algebra R K]
    [Algebra.EssFiniteType R K] {x : K} (hx : Transcendental R x) :
    ∃ k : IntermediateField R K, ∃ _ : Algebra (RatFunc k) K,
      FiniteDimensional (RatFunc k) K ∧ algebraMap (RatFunc k) K RatFunc.X = x := by
  obtain ⟨k, _, _, alg, _, fin, he⟩ := exists_curve_parameter hx
  exact ⟨k, alg, fin, he⟩

end Nyll.NeukirchUchida
