/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassInfinityPlace

/-! # Characterizing the horizontal pole of a Weierstrass curve -/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicCurve.RationalFunctionField

namespace WeierstrassCurve

/-- A place of the native Weierstrass function field lies over rational
infinity precisely when the horizontal coordinate has a pole there. -/
theorem restrict_eq_placeInfty_iff_ord_affineFunctionFieldX_neg
    {K : Type*} [Field K] [CharZero K] (W : WeierstrassCurve K) :
    let F := W.toAffine.FunctionField
    let _ : Algebra (RatFunc K) F := Affine.rationalFunctionFieldAlgebra W.toAffine
    let _ : IsScalarTower K (RatFunc K) F := IsScalarTower.of_algebraMap_eq fun a =>
      (Affine.rationalFunctionFieldMap_coefficients W.toAffine a).symm
    let _ : FiniteDimensional (RatFunc K) F :=
      Module.finite_of_finrank_pos (by rw [W.affineFunctionField_finrank_ratFunc]; decide)
    let _ : DecidableEq (RatFunc K) := Classical.decEq _
    ∀ w : Place K F, w.restrict (RatFunc K) = placeInfty K ↔
      w.ord W.toAffine.functionFieldX < 0 := by
  intro F hAlgebra hTower hFinite hDecidable w
  have hOrder : w.ord W.toAffine.functionFieldX =
      (w.ramificationIndex (RatFunc K) : ℤ) * (w.restrict (RatFunc K)).ord RatFunc.X := by
    rw [← W.toAffine.rationalFunctionFieldMap_X]
    exact w.ord_restrict RatFunc.X
  constructor
  · intro h
    rw [hOrder, h, ord_placeInfty_X]
    have he := w.ramificationIndex_pos (F := RatFunc K)
    omega
  · intro h
    apply eq_placeInfty_of_ord_X_neg
    rw [hOrder] at h
    by_contra! hz
    exact (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg _) hz)) h

end WeierstrassCurve
