/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.FunctionFields.WeierstrassFunctionFieldMap
public import Mathlib.RingTheory.Algebraic.Integral

/-! # The horizontal rational field of a Weierstrass equation -/

@[expose] public section

noncomputable section

open Polynomial

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : Affine K)

/-- Coefficients act on the original fraction field through the affine
coordinate ring. -/
abbrev functionFieldAlgebra : Algebra K W.FunctionField := inferInstance

/-- The actual horizontal rational field gives the quadratic extension
structure on the Weierstrass function field. -/
abbrev rationalFunctionFieldAlgebra : Algebra (RatFunc K) W.FunctionField :=
  W.rationalFunctionFieldMap.toAlgebra

/-- Evaluation at the generic horizontal coordinate is the original
polynomial inclusion into the function field. -/
theorem aeval_functionFieldX :
    letI := W.functionFieldAlgebra
    (Polynomial.aeval W.functionFieldX).toRingHom = W.polynomialFunctionFieldMap := by
  let : Algebra K W.FunctionField := W.functionFieldAlgebra
  apply Polynomial.ringHom_ext
  · intro a
    exact Polynomial.aeval_C _ _
  · exact Polynomial.aeval_X _

/-- The two generic coordinates of the original affine model satisfy its
Weierstrass polynomial. -/
theorem polynomial_eval₂_functionFieldXY :
    letI := W.functionFieldAlgebra
    W.polynomial.eval₂ (Polynomial.aeval W.functionFieldX).toRingHom W.functionFieldY = 0 := by
  let : Algebra K W.FunctionField := W.functionFieldAlgebra
  rw [aeval_functionFieldX]
  have h := congrArg (algebraMap W.CoordinateRing W.FunctionField)
    (AdjoinRoot.eval₂_root W.polynomial)
  rw [Polynomial.hom_eval₂, map_zero] at h
  exact h

/-- The generic coordinates satisfy the affine equation over the actual
fraction field. -/
theorem equation_iff_polynomial_eval₂
    {L : Type*} [Field L] [Algebra K L] (x y : L) :
    (W.map (algebraMap K L)).toAffine.Equation x y ↔
      W.polynomial.eval₂ (Polynomial.aeval x).toRingHom y = 0 := by
  change (W.map (algebraMap K L)).toAffine.polynomial.evalEval x y = 0 ↔
    W.polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap K L) x) y = 0
  rw [Polynomial.eval₂_eval₂RingHom_apply, WeierstrassCurve.Affine.map_polynomial]

theorem rationalFunctionFieldMap_coefficients :
    letI := W.functionFieldAlgebra
    ∀ a : K, W.rationalFunctionFieldMap (algebraMap K (RatFunc K) a) =
      algebraMap K W.FunctionField a := by
  let : Algebra K W.FunctionField := W.functionFieldAlgebra
  intro a
  change W.rationalFunctionFieldMap (algebraMap K[X] (RatFunc K) (C a)) = _
  exact IsFractionRing.lift_algebraMap W.polynomialFunctionFieldMap_injective (C a)

/-- A horizontal rational function keeps its transcendence in the actual
Weierstrass fraction field. -/
theorem transcendental_rationalFunctionFieldMap {f : RatFunc K} (hf : Transcendental K f) :
    letI := W.functionFieldAlgebra
    Transcendental K (W.rationalFunctionFieldMap f) := by
  let : Algebra K W.FunctionField := W.functionFieldAlgebra
  have h : (algebraMap K W.FunctionField).comp (RingHom.id K) =
      W.rationalFunctionFieldMap.comp (algebraMap K (RatFunc K)) :=
    RingHom.ext fun a => (W.rationalFunctionFieldMap_coefficients a).symm
  exact (transcendental_ringHom_iff_of_comp_eq (RingEquiv.refl K) W.rationalFunctionFieldMap
    W.rationalFunctionFieldMap.injective h).mpr hf

end WeierstrassCurve.Affine
