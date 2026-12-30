/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Cohomology.FiniteH0H1StructureSheafAlgClosed
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverSectionsOfUnitEquivStructureSheafSections
public import Nyll.AlgebraicCurves.Cohomology.LinearEquivCechH0CechH1SectionsOf
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.ModulesInvertibleNontrivialH0SectionsOf
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF

/-! # Vanishing above the canonical degree -/

@[expose] public section

universe u

open CategoryTheory AlgebraicCurve

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

theorem subsingleton_H1_sectionsOf_of_le_eulerChar_sub
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x]
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) (𝒱 : X.TwoAffineOpenCover)
    (h : 2 * (Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf :
      X.Modules)).H1 : ℤ) - 1
        ≤ ((Module.finrank K (𝒱.sectionsOf x M).H0 : ℤ) - Module.finrank K (𝒱.sectionsOf x M).H1)
          - ((Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf :
            X.Modules)).H0 : ℤ)
              - Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf :
                X.Modules)).H1)) :
    Subsingleton (𝒱.sectionsOf x M).H1 := by
  let _ := (baseToFunctionField x).toAlgebra
  obtain ⟨u, v, cover, left, right⟩ := properCurveCharts 𝒱 x
  obtain ⟨curve, _, finite, E, reached⟩ := curveGenusData x
  obtain ⟨D, ⟨a⟩, ⟨b⟩⟩ :=
    nonempty_linearEquiv_cechH0_and_cechH1_sectionsOf 𝒱 x u v M hM
  obtain ⟨_, finiteH1, sections, _, euler, _⟩ :=
    twoChartDimensions reached cover left right D a b
  obtain ⟨rank, genus⟩ := unitDimensions x 𝒱
  have large : 2 * (genusFF K X.functionField : ℤ) - 1 ≤ D.degree := by
    rw [genus, rank, euler] at h
    omega
  have : Algebra.EssFiniteType K X.functionField := essFiniteType_functionField x
  obtain ⟨_, formula⟩ := exists_canonicalDivisor_genusFF_riemannRoch K X.functionField
  have size := ell_of_canonical_formula formula D large
  refine Module.finrank_zero_iff.mp (show Module.finrank K (𝒱.sectionsOf x M).H1 = 0 from ?_)
  rw [sections, size] at euler
  omega

end AlgebraicGeometry.Scheme.Modules.IsInvertible
