/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Cohomology.FiniteH0H1StructureSheafSmoothProperCurve
public import Nyll.AlgebraicCurves.Places.Restriction.PlacesOfUnionEqUnivSupEqTop
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionDVRStalkIsClosed
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseDegEqOne
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosed

/-! # Genus and section ranks over an algebraically closed field -/

@[expose] public section

namespace AlgebraicCurve

universe u

open AlgebraicGeometry CategoryTheory

/-- Normalize the attained genus using the zero divisor. This construction
is independent of a choice of affine charts. -/
theorem curveGenusData {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of K)) [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x] :
    let _ := (baseToFunctionField x).toAlgebra
    IsCurveOver K X.functionField ∧ ConstantsAreBase K X.functionField ∧
      FiniteDimensional K (LSpace (0 : Divisor K X.functionField)) ∧
      ∃ D : Divisor K X.functionField, RiemannGenusReachedAt (genusFF K X.functionField) D := by
  intro alg
  have curve : IsCurveOver K X.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one x (RingEquiv.refl _) (fun _ => rfl)
  have : Algebra.EssFiniteType K X.functionField := essFiniteType_functionField x
  have constants : ConstantsAreBase K X.functionField := by
    obtain ⟨_, _, _, _⟩ := IsCurveOver.exists_separating_ratFunc_algebra (K := K)
      (F := X.functionField)
    exact constantsAreBase_of_isAlgClosed K X.functionField
  obtain ⟨places, finite, n, D, reached⟩ := stichtenothGenusExists_of_isCurveOver constants
  refine ⟨curve, constants, finite, D, ?_⟩
  have atZero := (indexOfSpecialty_eq_of_genusReached reached (0 : Divisor K X.functionField)).2
  rw [ell_zero_eq_one_of_constantsAreBase constants, map_zero,
    indexOfSpecialty_eq_finrank_H1] at atZero
  have normalized : (genusFF K X.functionField : ℤ) = n := by
    change (Module.finrank K (H1 (0 : Divisor K X.functionField)) : ℤ) = n
    omega
  rwa [normalized]

theorem finite_H0_H1_structureSheaf_of_isAlgClosed {K : Type u} [Field K]
    [IsAlgClosed K] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover)
    (c : C ⟶ Spec (CommRingCat.of K)) [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c] :
    let _ := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    Module.Finite K (𝒱.structureSheafSections c).H0 ∧ Module.Finite K (𝒱.structureSheafSections
      c).H1 ∧
      Module.finrank K (𝒱.structureSheafSections c).H0 = 1 ∧
      Module.finrank K (𝒱.structureSheafSections c).H1 =
        AlgebraicCurve.genusFF K C.functionField := by
  intro alg
  obtain ⟨curve, constants, finite, D, reached⟩ := curveGenusData c
  have ranks := finite_H0_H1_structureSheaf_of_smoothProperCurve 𝒱 c curve finite
    ⟨_, D, reached⟩
  exact ⟨ranks.1, ranks.2.1, ranks.2.2.1.trans (ell_zero_eq_one_of_constantsAreBase constants),
    ranks.2.2.2⟩

end AlgebraicCurve
