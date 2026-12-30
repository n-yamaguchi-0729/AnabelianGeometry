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
public import Nyll.AlgebraicCurves.Cohomology.LinearEquivCechH0CechH1
public import Nyll.AlgebraicCurves.Places.Restriction.PlacesOfUnionEqUnivSupEqTop
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionDVRStalkIsClosed
public import Nyll.AlgebraicCurves.Cohomology.CechRiemannRochGenusReached
public import Nyll.AlgebraicCurves.Cohomology.IndexOfSpecialtyEqFinrankH1
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-! # Structure sheaf cohomology from an affine pair on a proper curve -/

@[expose] public section

namespace AlgebraicCurve

universe u

open AlgebraicGeometry CategoryTheory

theorem properCurveCharts {K : Type u} [Field K] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover)
    (c : C ⟶ Spec (.of K)) [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c] :
    let _ := (baseToFunctionField c).toAlgebra
    Nonempty 𝒱.U0 ∧ Nonempty 𝒱.U1 ∧
    placesOf c 𝒱.U0 ∪ placesOf c 𝒱.U1 = Set.univ ∧
    (∃ v : Place K C.functionField, v ∉ placesOf c 𝒱.U0) ∧
    (∃ v : Place K C.functionField, v ∉ placesOf c 𝒱.U1) := by
  intro alg
  have proper (U : C.Opens) (aff : IsAffineOpen U) : U ≠ ⊤ := by
    intro eq
    subst U
    have : IsAffine (⊤ : C.Opens) := aff
    exact not_isAffine_of_isProper_of_smoothOfRelativeDimension_one c
      (IsAffine.of_isIso C.topIso.inv)
  have inhabited (U V : C.Opens) (cover : U ⊔ V = ⊤) (missing : V ≠ ⊤) : Nonempty U := by
    by_contra empty
    have bot : U = ⊥ := bot_unique (fun x hx => (empty ⟨⟨x, hx⟩⟩).elim)
    rw [bot, bot_sup_eq] at cover
    exact missing cover
  have l := proper _ 𝒱.isAffineOpen_U0
  have r := proper _ 𝒱.isAffineOpen_U1
  exact ⟨inhabited _ _ 𝒱.sup_eq_top r, inhabited _ _ ((sup_comm _ _).trans 𝒱.sup_eq_top) l,
    placesOf_union_eq_univ_of_sup_eq_top c _ _ 𝒱.sup_eq_top l r⟩

theorem finite_H0_H1_structureSheaf_of_smoothProperCurve {K : Type u} [Field
    K] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (hcurve : let _ := (AlgebraicCurve.baseToFunctionField c).toAlgebra
      AlgebraicCurve.IsCurveOver K C.functionField)
    (hL0 : let _ := (AlgebraicCurve.baseToFunctionField c).toAlgebra
      FiniteDimensional K ↥(AlgebraicCurve.LSpace (0 : AlgebraicCurve.Divisor K C.functionField)))
    (hreach : let _ := (AlgebraicCurve.baseToFunctionField c).toAlgebra
      ∃ (γ : ℤ) (D₀ : AlgebraicCurve.Divisor K C.functionField),
        AlgebraicCurve.RiemannGenusReachedAt γ D₀) :
    let _ := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    Module.Finite K (𝒱.structureSheafSections c).H0 ∧ Module.Finite K (𝒱.structureSheafSections
      c).H1 ∧
      Module.finrank K (𝒱.structureSheafSections c).H0
        = AlgebraicCurve.ell (0 : AlgebraicCurve.Divisor K C.functionField) ∧
      Module.finrank K (𝒱.structureSheafSections c).H1 =
        AlgebraicCurve.genusFF K C.functionField := by
  intro alg
  have : IsCurveOver K C.functionField := hcurve
  have : FiniteDimensional K (LSpace (0 : Divisor K C.functionField)) := hL0
  obtain ⟨u, v, cover, left, right⟩ := properCurveCharts 𝒱 c
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := nonempty_linearEquiv_cechH0_and_cechH1 𝒱 c u v
  obtain ⟨_, _, reached⟩ := hreach
  obtain ⟨finite, finite', dim, dim', _⟩ :=
    twoChartDimensions reached cover left right (0 : Divisor K C.functionField) a b
  exact ⟨finite, finite', dim, dim'.trans (indexOfSpecialty_eq_finrank_H1 _)⟩

end AlgebraicCurve
