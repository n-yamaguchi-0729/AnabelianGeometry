/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.AppLECongr

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.UnitSpreading

/-! # Global functions on smooth proper curves after affine base change -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace AlgebraicGeometry.SmoothProperCurve

theorem bijective_sections_of_geometricallyIntegral
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    [IsProper c] [Flat c] [LocallyOfFinitePresentation c] [GeometricallyIntegral c]
    (A : Type u) [CommRing A] [Algebra R A] :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom
      (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
    Function.Bijective (algebraMap A
      Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)) := by
  let π := pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)
  change Function.Bijective ((Scheme.ΓSpecIso (.of A)).inv ≫ π.appLE ⊤ ⊤ le_top).hom
  rw [Scheme.Hom.appLE_top_eq_appTop]
  open Stacks.AlgebraicGeometry.ProperFlatGlobalSections in
    exact bijective_globalRingHom_of_geometricallyIntegral π

theorem bijective_algebraMap_sections_baseChange_of_finiteMapData
    (R : Type u) [CommRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (_h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (A : Type u) [CommRing A] [Algebra R A] :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom
      (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
    Function.Bijective (algebraMap A
      Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)) := by
  exact bijective_sections_of_geometricallyIntegral c A

end AlgebraicGeometry.SmoothProperCurve
