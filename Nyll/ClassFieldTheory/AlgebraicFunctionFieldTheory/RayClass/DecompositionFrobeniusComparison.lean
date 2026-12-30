/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusDetection
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayClosure
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDecomposition

/-!
# Original decomposition values and the arithmetic ray Frobenius

At an interior place, the original decomposition image and the original
arithmetic degree determine its Frobenius value in the ray quotient. The
closed local image first supplies an actual local ray class at that integral
degree. Its normalized order is one, which identifies its local Artin image.

The normalization-prime statement uses the existing comparison of the literal
decomposition inclusion with the closed local Artin image. Both the specified
decomposition value and its arithmetic label remain the original ones.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve ClassFormation LocalClassFieldTheory

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [HasPrincipalDivisors k K]

/-- Inside the closed local image at an interior place, the original place
degree singles out the original arithmetic Frobenius value. -/
theorem eq_arithmeticRayFrobenius_of_mem_closure_of_degree
    (m : Modulus k K) (v : Place k K) (hv : m v = 0)
    (g : localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m)
    (hg : g ∈ (localRayAbsoluteArtin m v).range.topologicalClosure)
    (hdegree : rayAbelianDegree m g = Multiplicative.ofAdd
      ((v.extendConstants (algebraicClosure k K)).deg : ZHat)) :
    g = arithmeticRayFrobenius m v hv := by
  have hdegree' : rayAbelianDegree m g = Multiplicative.ofAdd
      ((1 * (v.extendConstants (algebraicClosure k K)).deg : ℤ) : ZHat) := by
    simpa only [one_mul, Int.cast_natCast] using hdegree
  obtain ⟨a, rfl⟩ := (mem_localRayAbsoluteArtin_range_iff m v g).mpr
    ⟨hg, 1, hdegree'⟩
  have horder : (localRayFactorOrder m v a).toAdd = 1 :=
    (rayAbelianDegree_localRayAbsoluteArtin_eq_iff m v a 1).mp hdegree'
  rw [localRayAbsoluteArtin_eq_arithmeticFrobenius_zpow m v hv, horder, zpow_one]

attribute [local instance] FunctionField.placeAmbientAlgebra FunctionField.placeAmbientTower

/-- An original normalization decomposition value with the original place
degree maps to the original local uniformizer Artin value in the ray quotient. -/
theorem rayProjection_eq_arithmeticFrobenius_of_decomposition_of_degree
    (m : Modulus k K) (v : Place k K) (hv : m v = 0)
    (Q : Ideal (integralClosure v.toValuationSubring (SeparableClosure K)))
    [Q.IsPrime] [Q.LiesOver (IsLocalRing.maximalIdeal v.toValuationSubring)]
    (a : localAbsoluteAbelianProfinite K)
    (ha : a ∈ FunctionField.placeAbsoluteDecomposition v Q)
    (hdegree : absoluteAbelianDegree k K a = Multiplicative.ofAdd
      ((v.extendConstants (algebraicClosure k K)).deg : ZHat)) :
    QuotientGroup.mk' (artinRaySubgroup m) a = arithmeticRayFrobenius m v hv := by
  have hclosure : QuotientGroup.mk' (artinRaySubgroup m) a ∈
      (localRayAbsoluteArtin m v).range.topologicalClosure := by
    rw [localRayAbsoluteArtin_closure_eq_decomposition m v Q]
    obtain ⟨d, rfl⟩ := ha
    exact ⟨d, rfl⟩
  apply eq_arithmeticRayFrobenius_of_mem_closure_of_degree m v hv _ hclosure
  rw [rayAbelianDegree_mk]
  exact hdegree

end FunctionField.RayClass
