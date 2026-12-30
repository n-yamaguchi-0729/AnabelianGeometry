/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassInfinityPlace

/-! # Finite places of an affine Weierstrass equation -/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicCurve.RationalFunctionField Polynomial

namespace WeierstrassCurve

universe u

/-- At a place of a monic Weierstrass cubic, the actual affine coordinate
ring is integral precisely when the place does not lie above infinity. -/
theorem affineCoordinateRing_mem_valuationSubring_iff {k : Type u} [Field k] [CharZero k]
    (W : WeierstrassCurve k) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    let A := W.toAffine.CoordinateRing
    let F := W.toAffine.FunctionField
    let _ : Algebra (RatFunc k) F := Affine.rationalFunctionFieldAlgebra W.toAffine
    let _ : IsScalarTower k (RatFunc k) F :=
      IsScalarTower.of_algebraMap_eq fun a =>
        (Affine.rationalFunctionFieldMap_coefficients W.toAffine a).symm
    let _ : FiniteDimensional (RatFunc k) F :=
      Module.finite_of_finrank_pos (by rw [W.affineFunctionField_finrank_ratFunc]; decide)
    let _ : DecidableEq (RatFunc k) := Classical.decEq _
    ∀ w : Place k F,
      (∀ a : A, algebraMap A F a ∈ w.toValuationSubring) ↔
        w.restrict (RatFunc k) ≠ placeInfty k := by
  intro A F hA hscalar hfin hdec w
  let v := w.restrict (RatFunc k)
  let B := w.toValuationSubring
  have hMap (g : k[X]) : W.toAffine.rationalFunctionFieldMap (algebraMap k[X] (RatFunc k) g) =
      W.toAffine.polynomialFunctionFieldMap g :=
    IsFractionRing.lift_algebraMap W.toAffine.polynomialFunctionFieldMap_injective g
  have hX (g : k[X]) : (algebraMap k[X] (RatFunc k) g) ∈ v.toValuationSubring ↔
      W.toAffine.polynomialFunctionFieldMap g ∈ B := by
    change _ ∈ (w.restrict (RatFunc k)).toValuationSubring ↔ _
    rw [Place.restrict_toValuationSubring]
    change W.toAffine.rationalFunctionFieldMap (algebraMap k[X] (RatFunc k) g) ∈ B ↔ _
    rw [hMap]
  constructor
  · intro h hi
    have hmem := (hX X).mpr (h (AdjoinRoot.of W.toAffine.polynomial X))
    have hord := v.ord_nonneg_of_mem hmem
    change (0 : ℤ) ≤ (w.restrict (RatFunc k)).ord (algebraMap k[X] (RatFunc k) X) at hord
    rw [hi, ord_placeInfty_algebraMap X_ne_zero, natDegree_X] at hord
    omega
  · intro hv
    have hpoly (g : k[X]) : W.toAffine.polynomialFunctionFieldMap g ∈ B :=
      (hX g).mp (algebraMap_polynomial_mem_of_ne_placeInfty k hv g)
    have hy₂ : W.toAffine.functionFieldY ^ 2 ∈ B := by
      rw [W.affineFunctionFieldY_sq h₁ h₃, hMap]
      exact hpoly W.affineBranchCubic.toPoly
    have hy : W.toAffine.functionFieldY ∈ B := by
      apply w.mem_toValuationSubring_of_ord_nonneg
      have hyord := w.ord_nonneg_of_mem hy₂
      rw [← zpow_natCast, w.ord_zpow] at hyord
      norm_num at hyord
      omega
    intro a
    obtain ⟨f, g, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq (W' := W.toAffine) a
    rw [map_add, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_one, mul_one]
    exact add_mem (hpoly f) (mul_mem (hpoly g) hy)

end WeierstrassCurve
