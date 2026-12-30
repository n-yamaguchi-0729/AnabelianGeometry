/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataLeIsUnitTwoAffineCover
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveTwoAffineCover

/-! # Finite maps of arbitrarily large invertible degree -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

universe u

namespace AlgebraicGeometry.SmoothProperCurve

theorem exists_finiteMapData_le_isUnit
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (m₀ : ℕ) :
    ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m ∧ IsUnit (𝔉.m : R) := by
  obtain ⟨initial, -⟩ := exists_initial_finite_map R c ε
  obtain ⟨F, bound, unit, -⟩ :=
    exists_finite_map_of_cover_bound R c ε initial.twoAffineOpenCover m₀
  exact ⟨F, bound, unit⟩

end AlgebraicGeometry.SmoothProperCurve
