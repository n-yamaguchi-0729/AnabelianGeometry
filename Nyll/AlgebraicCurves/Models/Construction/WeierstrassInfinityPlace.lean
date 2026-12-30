/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassFunctionFieldCoordinate
public import Nyll.AlgebraicCurves.Places.Rational.QuadraticPolynomialInfinity

/-! # The rational infinity place of a Weierstrass equation -/

public section

noncomputable section

open AlgebraicCurve AlgebraicCurve.RationalFunctionField

namespace WeierstrassCurve

/-- A Weierstrass equation `y² = x³ + a₂x² + a₄x + a₆` in characteristic
zero has a unique rational place over infinity for the `x` coordinate. -/
theorem existsUnique_affineFunctionFieldPlaceAtInfinity {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    let F := W.toAffine.FunctionField
    let _ : Algebra (RatFunc K) F :=
      Affine.rationalFunctionFieldAlgebra W.toAffine
    let _ : IsScalarTower K (RatFunc K) F :=
      IsScalarTower.of_algebraMap_eq fun a =>
        (Affine.rationalFunctionFieldMap_coefficients W.toAffine a).symm
    let _ : FiniteDimensional (RatFunc K) F :=
      Module.finite_of_finrank_pos (by rw [W.affineFunctionField_finrank_ratFunc]; decide)
    let _ : DecidableEq (RatFunc K) := Classical.decEq _
    ∃ w : Place K F,
      w.restrict (RatFunc K) = placeInfty K ∧ w.IsRational ∧ w.ramificationIndex (RatFunc K) = 2 ∧
      ∀ w' : Place K F, w'.restrict (RatFunc K) = placeInfty K → w' = w := by
  intro F hA hTower hFinite hDec
  have hdeg : W.affineBranchCubic.toPoly.natDegree = 3 := Cubic.natDegree_of_a_ne_zero one_ne_zero
  exact existsUnique_rationalPlace_over_infty_of_square_root_odd_degree
    W.affineFunctionField_finrank_ratFunc W.affineBranchCubic.toPoly
    (by rw [hdeg]) (Affine.functionFieldY W.toAffine) (W.affineFunctionFieldY_sq h₁ h₃)

end WeierstrassCurve
