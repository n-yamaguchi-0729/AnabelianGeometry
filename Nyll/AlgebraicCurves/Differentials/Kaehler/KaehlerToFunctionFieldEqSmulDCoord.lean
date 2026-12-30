/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Kaehler.FunctionField
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField

/-! # Integrality of generic differential coefficients on a chart -/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicCurve

theorem exists_kaehlerToFunctionField_eq_smul_dCoord_of_mem_placesOf
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [SmoothOfRelativeDimension 1 c]
    (U : X.Opens) [Nonempty U]
    (η : let := Scheme.TwoAffineOpenCover.algebraOfHom c U; Ω[Γ(X, U)⁄k])
    (v : let := (baseToFunctionField c).toAlgebra; Place k X.functionField)
    (hv : let := (baseToFunctionField c).toAlgebra; v ∈ placesOf c U) :
    let := (baseToFunctionField c).toAlgebra
    ∃ f ∈ v.toValuationSubring, kaehlerToFunctionField c U η = f • v.dCoord := by
  intro genericAlgebra
  let := Scheme.TwoAffineOpenCover.algebraOfHom c U
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : Algebra.EssFiniteType k X.functionField := essFiniteType_functionField c
  have : IsCurveOver k X.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one c (RingEquiv.refl _) (fun _ => rfl)
  obtain ⟨x, hx, _, image⟩ := hv
  have integral (s : Γ(X, U)) : (X.germToFunctionField U).hom s ∈ v.toValuationSubring := by
    change (X.germToFunctionField U).hom s ∈ v.toValuationSubring.toSubring
    rw [← image]
    exact ⟨X.presheaf.germ U x hx s, X.algebraMap_germ_eq_germToFunctionField hx s⟩
  let f : Γ(X, U) →ₐ[k] v.toValuationSubring :=
    { (X.germToFunctionField U).hom.codRestrict v.toValuationSubring.toSubring integral with
      commutes' := fun r => by
        apply Subtype.ext
        rw [Place.coe_algebraMap]
        exact germToFunctionField_algebraMap c U r }
  have : SMulCommClass k v.toValuationSubring X.functionField := IsScalarTower.to_smulCommClass
  rw [← kaehlerToFunctionField_factor c U f (fun _ => rfl) η]
  exact v.map_eq_smul_dCoord_of_isCurveOver _

end AlgebraicCurve
