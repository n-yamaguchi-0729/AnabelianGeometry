/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.KummerTheory.RationalCyclicRootCoordinate
public import Nyll.AlgebraicCurves.Places.Rational.RationalCyclicBoundaryPlaces
public import Nyll.AnabelianGeometry.KummerTheory.RationalSquareBoundaryLabelConverse

/-!
# The original cyclic labels lie on the actual source boundary

The finite place at r restricts to the original place at r^n under the power map. Combined
with the established actual pullback boundary comparison, this proves that every selected
radical and every root of unity over the omitted point 1 belongs to the source boundary.
-/

@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable

open AlgebraicCurve AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjSpace
open scoped RatFunc
attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

namespace AnabelianGeometry.KummerTheory

variable {k : Type} [Field k]

/-- The literal finite source label maps to its original power under restriction. -/
theorem ratFuncPower_restrict_placeOfPoint (n : ℕ) (hn : 0 < n) (r : k) :
    (RationalFunctionField.placeOfPoint k r).restrictAlong
      (ratFuncPowerHom k n hn) (ratFuncPowerHom_isIntegral k n hn) =
        RationalFunctionField.placeOfPoint k (r ^ n) := by
  apply ratFunc_place_eq_of_hasValue_coordinate (AlgEquiv.refl : RatFunc k ≃ₐ[k] RatFunc k)
    RatFunc.X rfl _ _ (r ^ n) _ (ratFunc_placeOfPoint_hasValue_X (r ^ n))
  apply (Place.hasValue_restrictAlong_iff (ratFuncPowerHom k n hn)
    (ratFuncPowerHom_isIntegral k n hn) (RationalFunctionField.placeOfPoint k r)
    RatFunc.X (r ^ n)).mpr
  rw [ratFuncPowerHom_X]
  exact (ratFunc_placeOfPoint_hasValue_X r).pow n

/-- The complete finite fibre is exactly the original primitive-root orbit of a radical. -/
theorem ratFuncPower_fiber_iff_rootOrbit (n : ℕ) (hn : 0 < n)
    (ζ : k) (hζ : IsPrimitiveRoot ζ n) (a r : k) (hr : r ^ n = a)
    (W : Place k (RatFunc k)) :
    W.restrictAlong (ratFuncPowerHom k n hn) (ratFuncPowerHom_isIntegral k n hn) =
        RationalFunctionField.placeOfPoint k a ↔
      ∃ i ∈ Finset.range n, W = RationalFunctionField.placeOfPoint k (ζ ^ i * r) := by
  constructor
  · intro hw
    have h := Place.hasValue_of_restrictAlong_eq (ratFuncPowerHom k n hn)
      (ratFuncPowerHom_isIntegral k n hn) W (RationalFunctionField.placeOfPoint k a)
      hw RatFunc.X a (ratFunc_placeOfPoint_hasValue_X a)
    rw [ratFuncPowerHom_X] at h
    exact ratFunc_eq_standardPlace_of_hasValue_power n hn ζ hζ W a r hr h
  · rintro ⟨i, _hi, rfl⟩
    rw [ratFuncPower_restrict_placeOfPoint, mul_pow, pow_right_comm ζ i n,
      hζ.pow_eq_one, one_pow, one_mul, hr]

/-- Actual source-boundary membership is equivalent to membership of the power label. -/
theorem rationalCyclicModel_finiteLabel_mem_boundary_iff
    {U : Scheme} (j : U ⟶ (projectiveLineRatFuncModel k).C) [IsOpenImmersion j]
    (p : (projectiveLineRatFuncModel k).C ⟶ (projectiveLineRatFuncModel k).C)
    (n : ℕ) (hn : 0 < n)
    (hplaces : ∀ y : closedPoints (projectiveLineRatFuncModel k).C,
      ∃ hy : p.base y.val ∈ closedPoints (projectiveLineRatFuncModel k).C,
        (projectiveLineRatFuncModel k).placeOfPoint ⟨p.base y.val, hy⟩ =
          ((projectiveLineRatFuncModel k).placeOfPoint y).restrictAlong
            (ratFuncPowerHom k n hn) (ratFuncPowerHom_isIntegral k n hn))
    (r : k) :
    RationalFunctionField.placeOfPoint k r ∈
        (projectiveLineRatFuncModel k).openBoundaryPlaces (pullback.fst p j) ↔
      RationalFunctionField.placeOfPoint k (r ^ n) ∈
        (projectiveLineRatFuncModel k).openBoundaryPlaces j := by
  rw [CurveModel.openBoundaryPlaces_pullback_iff_restrictAlong
    (projectiveLineRatFuncModel k) (projectiveLineRatFuncModel k) p
    (ratFuncPowerHom k n hn) (ratFuncPowerHom_isIntegral k n hn) hplaces j,
    ratFuncPower_restrict_placeOfPoint]

/-- Every original n-th root of unity is an actual omitted source point above 1. -/
theorem rationalCyclicModel_rootsOfUnity_mem_boundary
    {U : Scheme} (j : U ⟶ (projectiveLineRatFuncModel k).C) [IsOpenImmersion j]
    (p : (projectiveLineRatFuncModel k).C ⟶ (projectiveLineRatFuncModel k).C)
    (n : ℕ) (hn : 0 < n)
    (hplaces : ∀ y : closedPoints (projectiveLineRatFuncModel k).C,
      ∃ hy : p.base y.val ∈ closedPoints (projectiveLineRatFuncModel k).C,
        (projectiveLineRatFuncModel k).placeOfPoint ⟨p.base y.val, hy⟩ =
          ((projectiveLineRatFuncModel k).placeOfPoint y).restrictAlong
            (ratFuncPowerHom k n hn) (ratFuncPowerHom_isIntegral k n hn))
    (h1 : RationalFunctionField.placeOfPoint k 1 ∈
      (projectiveLineRatFuncModel k).openBoundaryPlaces j) (ζ : rootsOfUnity n k) :
    RationalFunctionField.placeOfPoint k (ζ.val : k) ∈
      (projectiveLineRatFuncModel k).openBoundaryPlaces (pullback.fst p j) := by
  rw [rationalCyclicModel_finiteLabel_mem_boundary_iff j p n hn hplaces,
    (mem_rootsOfUnity' n ζ.val).mp ζ.property]
  exact h1

end AnabelianGeometry.KummerTheory
