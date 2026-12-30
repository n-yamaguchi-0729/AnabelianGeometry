/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassAffineScheme
public import Nyll.AlgebraicCurves.Models.FunctionFields.WeierstrassFunctionFieldCoordinates

/-! # The quadratic projection of the affine Weierstrass function field -/

@[expose] public section

noncomputable section

open Polynomial

namespace WeierstrassCurve

universe u

variable {K : Type u} [Field K]

/-- The rank of the rational-function inclusion is two, as witnessed by the
coordinate-ring basis `1,y`. -/
theorem affineFunctionField_finrank_ratFunc (W : WeierstrassCurve K) :
    let _ : Algebra (RatFunc K) W.toAffine.FunctionField :=
      W.toAffine.rationalFunctionFieldAlgebra
    Module.finrank (RatFunc K) W.toAffine.FunctionField = 2 := by
  intro hAlg
  let : IsScalarTower K[X] (RatFunc K) W.toAffine.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun f =>
      (IsFractionRing.lift_algebraMap W.toAffine.polynomialFunctionFieldMap_injective f).symm
  rw [IsFractionRing.finrank_eq K[X] (RatFunc K) W.toAffine.CoordinateRing W.toAffine.FunctionField]
  exact Module.finrank_eq_card_basis (Affine.CoordinateRing.basis W.toAffine)

/-- The original `x` and `y` satisfy the quadratic function-field equation. -/
theorem affineFunctionFieldY_sq (W : WeierstrassCurve K)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    W.toAffine.functionFieldY ^ 2 = W.toAffine.rationalFunctionFieldMap
      (algebraMap K[X] (RatFunc K) W.affineBranchCubic.toPoly) := by
  let f := W.affineBranchCubic.toPoly
  have hMap : W.toAffine.rationalFunctionFieldMap (algebraMap K[X] (RatFunc K) f) =
      W.toAffine.polynomialFunctionFieldMap f :=
    IsFractionRing.lift_algebraMap W.toAffine.polynomialFunctionFieldMap_injective f
  change W.toAffine.functionFieldY ^ 2 = W.toAffine.rationalFunctionFieldMap _
  rw [hMap, Affine.functionFieldY, ← map_pow]
  change (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) _ =
    (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) _
  apply congrArg (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)
  have he := AdjoinRoot.eval₂_root W.toAffine.polynomial
  have hf : W.toAffine.polynomial = X ^ 2 - C W.affineBranchCubic.toPoly := by
    simp only [Affine.polynomial, affineBranchCubic, Cubic.toPoly, h₁, h₃, map_zero, zero_mul,
      add_zero, map_one, one_mul]
  change (AdjoinRoot.root W.toAffine.polynomial) ^ 2 =
    (AdjoinRoot.of W.toAffine.polynomial) W.affineBranchCubic.toPoly
  have hh (q : K[X][X]) (m : K[X] →+* W.toAffine.CoordinateRing)
      (z : W.toAffine.CoordinateRing) (hq : q = X ^ 2 - C W.affineBranchCubic.toPoly) :
      q.eval₂ m z = z ^ 2 - m W.affineBranchCubic.toPoly := by
    rw [hq, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  exact sub_eq_zero.mp ((hh _ _ _ hf).symm.trans he)

end WeierstrassCurve
