/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.FunctionFields.WeierstrassFunctionFieldCoordinates
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.EllipticCoprimeDegreeHorizontalDegrees

/-! # The actual affine function-field maps of the two elliptic formulas -/

@[expose] public section

noncomputable section

open WeierstrassCurve.Affine

namespace AnabelianGeometry.PuncturedElliptic

variable {K : Type*} [Field K] [CharZero K] {b : K}

omit [CharZero K] in
private theorem transcendental_of_horizontal_finrank {f : RatFunc K}
    (hf : Module.finrank (IntermediateField.adjoin K {f}) (RatFunc K) ≠ 0) :
    Transcendental K f := by
  apply RatFunc.transcendental_of_ne_C
  intro h
  obtain ⟨hN, hD⟩ := (RatFunc.eq_C_iff f).mp h
  exact hf (by rw [RatFunc.finrank_eq_max_natDegree, hN, hD, max_self])

omit [CharZero K] in
private theorem sourceCurve_map {L : Type*} [Field L] (f : K →+* L) :
    (sourceCurve b).map f = sourceCurve (f b) := by
  simp only [sourceCurve, WeierstrassCurve.map, map_zero, map_mul, map_sub, map_one, map_ofNat]

omit [CharZero K] in
private theorem sourceCurve_equation_functionField :
    let W := (sourceCurve b).toAffine
    letI := W.functionFieldAlgebra
    (sourceCurve (algebraMap K W.FunctionField b)).toAffine.Equation W.functionFieldX
      W.functionFieldY := by
  intro W
  let : Algebra K W.FunctionField := W.functionFieldAlgebra
  have hW : W.map (algebraMap K W.FunctionField) =
      (sourceCurve (algebraMap K W.FunctionField b)).toAffine :=
    sourceCurve_map (algebraMap K W.FunctionField)
  rw [← hW, equation_iff_polynomial_eval₂]
  exact W.polynomial_eval₂_functionFieldXY

/-- On the actual Weierstrass fraction fields, the degree-two formulas give
an embedding with the specified horizontal and vertical coordinates. -/
theorem exists_degreeTwoFunctionFieldMap (hb : b ^ 2 - 18 * b + 9 = 0) :
    let W := (sourceCurve b).toAffine
    let V := (targetCurve b).toAffine
    letI := W.functionFieldAlgebra
    letI := V.functionFieldAlgebra
    let β := algebraMap K W.FunctionField b
    ∃ f : V.FunctionField →ₐ[K] W.FunctionField,
      f V.functionFieldX = degreeTwoX β W.functionFieldX ∧
      f V.functionFieldY = degreeTwoY β W.functionFieldX W.functionFieldY := by
  intro W V
  let : Algebra K W.FunctionField := W.functionFieldAlgebra
  let : Algebra K V.FunctionField := V.functionFieldAlgebra
  intro β
  let k := algebraMap K W.FunctionField
  have hβ : β ^ 2 - 18 * β + 9 = 0 := by
    simpa only [β, map_sub, map_add, map_pow, map_mul, map_ofNat, map_zero] using congrArg k hb
  have hX : W.functionFieldX ≠ 0 := by
    rw [← W.rationalFunctionFieldMap_X]
    exact (_root_.map_ne_zero W.rationalFunctionFieldMap).mpr (RatFunc.X_ne_zero (K := K))
  let x := degreeTwoX β W.functionFieldX
  let y := degreeTwoY β W.functionFieldX W.functionFieldY
  let r := degreeTwoX (algebraMap K (RatFunc K) b) (RatFunc.X : RatFunc K)
  have hr : Transcendental K r := transcendental_of_horizontal_finrank (by
    rw [show Module.finrank (IntermediateField.adjoin K {r}) (RatFunc K) = 2
      from degreeTwoX_finrank hb]
    decide)
  have hrx : W.rationalFunctionFieldMap r = x := by
    simp only [x, β, r, degreeTwoX, map_div₀, map_pow, map_mul, map_sub, map_add,
      map_ofNat, map_one, W.rationalFunctionFieldMap_X, W.rationalFunctionFieldMap_coefficients]
  have hx : Transcendental K x := hrx ▸ W.transcendental_rationalFunctionFieldMap hr
  have hV : V.map k = (targetCurve β).toAffine := by
    ext <;> simp only [V, β, WeierstrassCurve.toAffine, targetCurve, WeierstrassCurve.map,
      k, map_zero, map_mul, map_sub, map_one, map_ofNat, map_neg]
  have hEq : (V.map k).Equation x y := by
    rw [hV]
    exact degreeTwo_equation hβ hX sourceCurve_equation_functionField
  obtain ⟨f, hfX, hfY, hCoe⟩ := V.exists_functionFieldMap_of_transcendental hx
    ((V.equation_iff_polynomial_eval₂ x y).mp hEq)
  exact ⟨{ f with commutes' := hCoe }, hfX, hfY⟩

/-- On the actual Weierstrass fraction fields, the degree-three formulas give
an embedding into the same source field. -/
theorem exists_degreeThreeFunctionFieldMap (hb : b ^ 2 - 18 * b + 9 = 0)
    {e : K} (he : e ^ 2 = -6) :
    let W := (sourceCurve b).toAffine
    let V := (targetCurve b).toAffine
    letI := W.functionFieldAlgebra
    letI := V.functionFieldAlgebra
    let β := algebraMap K W.FunctionField b
    let ε := algebraMap K W.FunctionField e
    ∃ f : V.FunctionField →ₐ[K] W.FunctionField,
      f V.functionFieldX = degreeThreeX β W.functionFieldX ∧
      f V.functionFieldY = degreeThreeY β ε W.functionFieldX W.functionFieldY := by
  intro W V
  let : Algebra K W.FunctionField := W.functionFieldAlgebra
  let : Algebra K V.FunctionField := V.functionFieldAlgebra
  intro β ε
  let k := algebraMap K W.FunctionField
  let : CharZero W.FunctionField := charZero_of_injective_algebraMap k.injective
  have hβ : β ^ 2 - 18 * β + 9 = 0 := by
    simpa only [β, map_sub, map_add, map_pow, map_mul, map_ofNat, map_zero] using congrArg k hb
  have hε : ε ^ 2 = -6 := by
    simpa only [ε, map_pow, map_neg, map_ofNat] using congrArg k he
  have hX : W.functionFieldX ≠ 1 := by
    rw [← W.rationalFunctionFieldMap_X, ← map_one W.rationalFunctionFieldMap]
    apply W.rationalFunctionFieldMap.injective.ne
    intro h
    exact (RatFunc.transcendental_X (K := K)) (h.symm ▸ isAlgebraic_one)
  let x := degreeThreeX β W.functionFieldX
  let y := degreeThreeY β ε W.functionFieldX W.functionFieldY
  let r := degreeThreeX (algebraMap K (RatFunc K) b) (RatFunc.X : RatFunc K)
  have hr : Transcendental K r := transcendental_of_horizontal_finrank (by
    rw [show Module.finrank (IntermediateField.adjoin K {r}) (RatFunc K) = 3
      from degreeThreeX_finrank hb]
    decide)
  have hrx : W.rationalFunctionFieldMap r = x := by
    simp only [x, β, r, degreeThreeX, degreeThreeQuotientX, map_div₀, map_neg, map_pow,
      map_mul, map_sub, map_add, map_ofNat, map_one, W.rationalFunctionFieldMap_X,
      W.rationalFunctionFieldMap_coefficients]
  have hx : Transcendental K x := hrx ▸ W.transcendental_rationalFunctionFieldMap hr
  have hV : V.map k = (targetCurve β).toAffine := by
    ext <;> simp only [V, β, WeierstrassCurve.toAffine, targetCurve, WeierstrassCurve.map,
      k, map_zero, map_mul, map_sub, map_one, map_ofNat, map_neg]
  have hEq : (V.map k).Equation x y := by
    rw [hV]
    exact degreeThree_equation hβ hε hX sourceCurve_equation_functionField
  obtain ⟨f, hfX, hfY, hCoe⟩ := V.exists_functionFieldMap_of_transcendental hx
    ((V.equation_iff_polynomial_eval₂ x y).mp hEq)
  exact ⟨{ f with commutes' := hCoe }, hfX, hfY⟩

end AnabelianGeometry.PuncturedElliptic
