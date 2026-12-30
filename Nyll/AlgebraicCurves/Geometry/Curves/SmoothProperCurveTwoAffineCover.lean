/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Models.Gluing.SmoothProperCurveTwoChartPoleDatum
public import Nyll.AlgebraicCurves.Models.Gluing.OpensIsAffineOpenFiniteAevalTwoChart
public import Nyll.AlgebraicCurves.Models.Gluing.OpensIsAffineOpenFiniteAevalTwoChartRight
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveSectionInvModulePowKerDisjoint

/-! # Affine charts attached to an initial finite map -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

universe u

namespace AlgebraicGeometry.SmoothProperCurve

theorem exists_initial_finite_map
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) :
    ∃ F : FiniteMapData c ε, 1 ≤ F.m ∧ F.HasPoleRank := by
  obtain ⟨m, hm, s, hs⟩ := exists_section_invModule_pow_ker_disjoint R c ε
  obtain ⟨F, eq, rank⟩ := exists_finite_map_of_pole_section R c ε m hm s hs
  exact ⟨F, eq.symm ▸ hm, rank⟩

theorem exists_twoAffineOpenCover_of_section
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) :
    ∃ 𝒱 : C.TwoAffineOpenCover,
      Set.range ε.val.base ⊆ (𝒱.U0 : Set C) ∧ (𝒱.U1 : Set C) = (Set.range ε.val.base)ᶜ := by
  obtain ⟨F, -⟩ := exists_initial_finite_map R c ε
  exact ⟨F.twoAffineOpenCover, F.range_subset_twoAffineOpenCover_U0,
    F.twoAffineOpenCover_U1_eq_compl⟩

end AlgebraicGeometry.SmoothProperCurve
