/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AbelJacobiFamily
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH1SectionsOfUnitEqFinrankH0EqOne

import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH0UnitFibreEqOne
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections

/-!
The unit sheaf on a geometric fibre has a one-dimensional space of sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.RelPicard.finrank_H0_unit_fibre_eq_one
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (𝒱 : (pullback c s).TwoAffineOpenCover) :
    Module.finrank k (𝒱.sectionsOf (pullback.snd c s) (𝟙_ (pullback c s).Modules)).H0 = 1 := by
  let q := pullback.snd c s
  have : GeometricallyIntegral q := inferInstanceAs (GeometricallyIntegral (pullback.snd c s))
  have : IsProper q := inferInstanceAs (IsProper (pullback.snd c s))
  have : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop) :=
    isIso_globalSections_of_geometricallyIntegral k q
  exact Scheme.TwoAffineOpenCover.finrank_unit_of_bijective q 𝒱
    (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop))
