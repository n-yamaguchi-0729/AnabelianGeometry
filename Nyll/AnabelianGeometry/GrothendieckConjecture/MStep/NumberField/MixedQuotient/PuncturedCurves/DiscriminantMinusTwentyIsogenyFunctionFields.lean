/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.FunctionFields.WeierstrassMapDegreeFromHorizontal
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.DiscriminantMinusTwentyIsogenyHorizontal

/-! # The native function-field maps for the discriminant −20 isogenies -/

@[expose] public section

noncomputable section

open WeierstrassCurve.Affine

namespace AnabelianGeometry.PuncturedElliptic

variable {K : Type*} [Field K] {b : K}

private theorem discriminantMinusTwentySource_map {L : Type*} [Field L] (f : K →+* L) :
    (discriminantMinusTwentySource b).map f = discriminantMinusTwentySource (f b) := by
  simp only [discriminantMinusTwentySource, discriminantMinusTwentyCoeff,
    WeierstrassCurve.map, map_zero, map_mul, map_pow, map_sub, map_div₀, map_ofNat]

private theorem discriminantMinusTwentyTarget_map {L : Type*} [Field L] (f : K →+* L) :
    (discriminantMinusTwentyTarget b).map f = discriminantMinusTwentyTarget (f b) := by
  simp only [discriminantMinusTwentyTarget, discriminantMinusTwentyCoeff,
    WeierstrassCurve.map, map_zero, map_mul, map_pow, map_sub, map_div₀, map_neg, map_ofNat]

private theorem discriminantMinusTwentySource_equation_functionField :
    let W := (discriminantMinusTwentySource b).toAffine
    letI := W.functionFieldAlgebra
    (discriminantMinusTwentySource (algebraMap K W.FunctionField b)).toAffine.Equation
      W.functionFieldX W.functionFieldY := by
  intro W
  let : Algebra K W.FunctionField := W.functionFieldAlgebra
  have hW : W.map (algebraMap K W.FunctionField) =
      (discriminantMinusTwentySource (algebraMap K W.FunctionField b)).toAffine :=
    discriminantMinusTwentySource_map (algebraMap K W.FunctionField)
  rw [← hW, equation_iff_polynomial_eval₂]
  exact W.polynomial_eval₂_functionFieldXY

variable [CharZero K]

/-- The degree-two formula embeds the target function field in the source
function field with extension degree two. -/
theorem exists_discriminantMinusTwentyTwoFunctionFieldMap
    (hb : b ^ 4 - 20 * b ^ 3 + 182 * b ^ 2 - 180 * b + 81 = 0) :
    let W := (discriminantMinusTwentySource b).toAffine
    let V := (discriminantMinusTwentyTarget b).toAffine
    letI := W.functionFieldAlgebra
    letI := V.functionFieldAlgebra
    let β := algebraMap K W.FunctionField b
    ∃ f : V.FunctionField →ₐ[K] W.FunctionField,
      f V.functionFieldX = discriminantMinusTwentyTwoX β W.functionFieldX ∧
      f V.functionFieldY = discriminantMinusTwentyTwoY β W.functionFieldX W.functionFieldY ∧
      letI := f.toRingHom.toAlgebra
      Module.finrank V.FunctionField W.FunctionField = 2 := by
  intro W V
  let : Algebra K W.FunctionField := W.functionFieldAlgebra
  let : Algebra K V.FunctionField := V.functionFieldAlgebra
  intro β
  let k := algebraMap K W.FunctionField
  have hX : W.functionFieldX ≠ 0 := by
    rw [← W.rationalFunctionFieldMap_X]
    exact (_root_.map_ne_zero W.rationalFunctionFieldMap).mpr (RatFunc.X_ne_zero (K := K))
  let x := discriminantMinusTwentyTwoX β W.functionFieldX
  let y := discriminantMinusTwentyTwoY β W.functionFieldX W.functionFieldY
  let r := discriminantMinusTwentyTwoX (algebraMap K (RatFunc K) b) (RatFunc.X : RatFunc K)
  have hR : Module.finrank (IntermediateField.adjoin K {r}) (RatFunc K) = 2 :=
    discriminantMinusTwentyTwoX_finrank hb
  have hr : Transcendental K r := RatFunc.transcendental_of_adjoin_finrank_ne_zero (by
    rw [hR]
    decide)
  have hrx : W.rationalFunctionFieldMap r = x := by
    simp only [x, β, r, discriminantMinusTwentyTwoX, discriminantMinusTwentyCoeff, map_div₀,
      map_pow, map_mul, map_sub, map_add, map_ofNat, W.rationalFunctionFieldMap_X,
      W.rationalFunctionFieldMap_coefficients]
  have hx : Transcendental K x := hrx ▸ W.transcendental_rationalFunctionFieldMap hr
  have hV : V.map k = (discriminantMinusTwentyTarget β).toAffine :=
    discriminantMinusTwentyTarget_map k
  have hEq : (V.map k).Equation x y := by
    rw [hV]
    exact discriminantMinusTwentyTwo_equation hX
      discriminantMinusTwentySource_equation_functionField
  obtain ⟨f, hfX, hfY, hCoe⟩ := V.exists_functionFieldMap_of_transcendental hx
    ((V.equation_iff_polynomial_eval₂ x y).mp hEq)
  let fₐ : V.FunctionField →ₐ[K] W.FunctionField := { f with commutes' := hCoe }
  exact ⟨fₐ, hfX, hfY,
    (W.functionFieldMap_finrank_eq_horizontal V hr fₐ (hfX.trans hrx.symm)).trans hR⟩

/-- The degree-three formula embeds the same target function field in the
same source function field with extension degree three. -/
theorem exists_discriminantMinusTwentyThreeFunctionFieldMap
    (hb : b ^ 4 - 20 * b ^ 3 + 182 * b ^ 2 - 180 * b + 81 = 0)
    {u : K} (hu : u ^ 2 = discriminantMinusTwentyScale b) :
    let W := (discriminantMinusTwentySource b).toAffine
    let V := (discriminantMinusTwentyTarget b).toAffine
    letI := W.functionFieldAlgebra
    letI := V.functionFieldAlgebra
    let β := algebraMap K W.FunctionField b
    let υ := algebraMap K W.FunctionField u
    ∃ f : V.FunctionField →ₐ[K] W.FunctionField,
      f V.functionFieldX = discriminantMinusTwentyThreeX β W.functionFieldX ∧
      f V.functionFieldY = discriminantMinusTwentyThreeY β υ W.functionFieldX W.functionFieldY ∧
      letI := f.toRingHom.toAlgebra
      Module.finrank V.FunctionField W.FunctionField = 3 := by
  intro W V
  let : Algebra K W.FunctionField := W.functionFieldAlgebra
  let : Algebra K V.FunctionField := V.functionFieldAlgebra
  intro β υ
  let k := algebraMap K W.FunctionField
  let : CharZero W.FunctionField := charZero_of_injective_algebraMap k.injective
  have hβ : β ^ 4 - 20 * β ^ 3 + 182 * β ^ 2 - 180 * β + 81 = 0 := by
    simpa only [β, map_pow, map_mul, map_add, map_sub, map_ofNat, map_zero] using congrArg k hb
  have hυ : υ ^ 2 = discriminantMinusTwentyScale β := by
    simpa only [β, υ, discriminantMinusTwentyScale, map_pow, map_neg, map_sub, map_add,
      map_mul, map_div₀, map_ofNat] using congrArg k hu
  have hX : W.functionFieldX ≠ 1 := by
    rw [← W.rationalFunctionFieldMap_X, ← map_one W.rationalFunctionFieldMap]
    apply W.rationalFunctionFieldMap.injective.ne
    intro h
    exact (RatFunc.transcendental_X (K := K)) (h.symm ▸ isAlgebraic_one)
  let x := discriminantMinusTwentyThreeX β W.functionFieldX
  let y := discriminantMinusTwentyThreeY β υ W.functionFieldX W.functionFieldY
  let r := discriminantMinusTwentyThreeX (algebraMap K (RatFunc K) b) (RatFunc.X : RatFunc K)
  have hR : Module.finrank (IntermediateField.adjoin K {r}) (RatFunc K) = 3 :=
    discriminantMinusTwentyThreeX_finrank hb
  have hr : Transcendental K r := RatFunc.transcendental_of_adjoin_finrank_ne_zero (by
    rw [hR]
    decide)
  have hrx : W.rationalFunctionFieldMap r = x := by
    simp only [x, β, r, discriminantMinusTwentyThreeX, discriminantMinusTwentyQuotientX,
      discriminantMinusTwentyShift, discriminantMinusTwentyScale, discriminantMinusTwentyCoeff,
      discriminantMinusTwentyQuotientT, discriminantMinusTwentyQuotientU,
      map_div₀, map_neg, map_pow, map_mul, map_sub, map_add, map_ofNat, map_one,
      W.rationalFunctionFieldMap_X, W.rationalFunctionFieldMap_coefficients]
  have hx : Transcendental K x := hrx ▸ W.transcendental_rationalFunctionFieldMap hr
  have hV : V.map k = (discriminantMinusTwentyTarget β).toAffine :=
    discriminantMinusTwentyTarget_map k
  have hEq : (V.map k).Equation x y := by
    rw [hV]
    exact discriminantMinusTwentyThree_equation hβ hυ hX
      discriminantMinusTwentySource_equation_functionField
  obtain ⟨f, hfX, hfY, hCoe⟩ := V.exists_functionFieldMap_of_transcendental hx
    ((V.equation_iff_polynomial_eval₂ x y).mp hEq)
  let fₐ : V.FunctionField →ₐ[K] W.FunctionField := { f with commutes' := hCoe }
  exact ⟨fₐ, hfX, hfY,
    (W.functionFieldMap_finrank_eq_horizontal V hr fₐ (hfX.trans hrx.symm)).trans hR⟩

end AnabelianGeometry.PuncturedElliptic
