/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveCurveModelIsoPullbackFunctionFieldGermEq
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralAlgClosed

/-! # A smooth proper integral curve is its own model -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve

universe u

namespace AlgebraicGeometry.SmoothProperCurve

theorem exists_curveModel_iso_with_germs
    (k : Type u) [Field k] (Y : Scheme.{u}) (πY : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [IsProper πY] [SmoothOfRelativeDimension 1 πY] :
    let : Algebra k Y.functionField := (baseToFunctionField πY).toAlgebra
    ∃ (_ : IsCurveOver k Y.functionField) (_ : Algebra.EssFiniteType k Y.functionField)
      (M : CurveModel k Y.functionField) (e : M.C ≅ Y),
      e.hom ≫ πY = M.toBase ∧
      ∀ (U : Y.Opens) [Nonempty (Scheme.Opens.toScheme U)] [Nonempty (Scheme.Opens.toScheme (e.hom
        ⁻¹ᵁ U))]
        (t : Γ(Y, U)),
        M.ffEquiv.symm (M.C.germToFunctionField (e.hom ⁻¹ᵁ U) ((e.hom.app U).hom t)) =
          Y.germToFunctionField U t := by
  intro A
  obtain ⟨curve, finite⟩ := literalCurveModel_functionField_properties πY
  exact ⟨curve, finite, literalCurveModel πY, Iso.refl Y, Category.id_comp πY,
    fun U _ _ t => literalCurveModel_germToFunctionField πY U t⟩

theorem exists_curveModel_iso_germToFunctionField_eq_of_isAlgClosed
    (k : Type) [Field k] [IsAlgClosed k] (Y : Scheme.{0}) (πY : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [IsProper πY] [SmoothOfRelativeDimension 1 πY] :
    let : Algebra k Y.functionField := (baseToFunctionField πY).toAlgebra
    ∃ (_ : IsCurveOver k Y.functionField) (_ : Algebra.EssFiniteType k Y.functionField)
      (M : CurveModel k Y.functionField) (e : M.C ≅ Y),
      e.hom ≫ πY = M.toBase ∧
      ∀ (U : Y.Opens) [Nonempty (Scheme.Opens.toScheme U)] [Nonempty (Scheme.Opens.toScheme (e.hom
        ⁻¹ᵁ U))]
        (t : Γ(Y, U)),
        M.ffEquiv.symm (M.C.germToFunctionField (e.hom ⁻¹ᵁ U) ((e.hom.app U).hom t)) =
          Y.germToFunctionField U t :=
  exists_curveModel_iso_with_germs k Y πY

end AlgebraicGeometry.SmoothProperCurve
