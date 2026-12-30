/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.SchemeTheory.FunctionFields.ScalarFunctoriality

/-! # The coordinates of a curve over its own field of rational functions -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicCurve

universe u

variable {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]

/-- The original scheme and function field, with places obtained from centres. -/
noncomputable abbrev literalCurveModel := CurveModel.ofSmoothProperCurve c

/-- Smoothness suffices over an arbitrary ground field. -/
theorem literalCurveModel_functionField_properties :
    let _ : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
    IsCurveOver k C.functionField ∧ Algebra.EssFiniteType k C.functionField := by
  intro A
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  refine ⟨?_, essFiniteType_functionField c⟩
  exact isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
    c (RingEquiv.refl C.functionField) (fun _ => rfl)

@[simp] theorem literalCurveModel_C :
    let _ : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
    (literalCurveModel c).C = C := rfl

@[simp] theorem literalCurveModel_toBase :
    let _ : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
    (literalCurveModel c).toBase = c := rfl

@[simp] theorem literalCurveModel_ffEquiv :
    let _ : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
    (literalCurveModel c).ffEquiv = RingEquiv.refl C.functionField := rfl

theorem literalCurveModel_germToFunctionField
    (U : C.Opens) [Nonempty (Scheme.Opens.toScheme U)] (t : Γ(C, U)) :
    let _ : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
    (literalCurveModel c).ffEquiv.symm (C.germToFunctionField U t) =
      C.germToFunctionField U t := rfl

end AlgebraicCurve
