/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveRingEquivFunctionField

/-! # Smooth integral curves over perfect fields -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve

universe u v

namespace AlgebraicCurves.Models.Proofs.IsCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one

/-- Generic finiteness and differential rank, with the structure map as coefficient map. -/
theorem SmoothModelFunctionField.stageA {K : Type u} [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of K)) [IsIntegral C] [SmoothOfRelativeDimension 1 c] :
    let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
    Algebra.EssFiniteType K C.functionField ∧ Module.rank C.functionField Ω[C.functionField⁄K] =
      1 := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  exact ⟨essFiniteType_functionField c, genericDifferentialRank c⟩

end AlgebraicCurves.Models.Proofs.IsCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one

theorem AlgebraicCurve.isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
    {K : Type u} [Field K] [PerfectField K] {F : Type v} [Field F] [Algebra K F]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of K)) [IsIntegral C]
    [SmoothOfRelativeDimension 1 c] (φ : F ≃+* C.functionField)
    (hφ : ∀ a : K, φ (algebraMap K F a) = baseToFunctionField c a) :
    IsCurveOver K F :=
  isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one c φ hφ
