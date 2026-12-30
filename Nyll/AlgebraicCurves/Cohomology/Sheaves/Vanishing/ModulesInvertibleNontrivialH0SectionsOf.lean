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

/-! # Global sections from the Euler characteristic -/

@[expose] public section

universe u

open CategoryTheory AlgebraicCurve

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

/-- Both numerical invariants of the unit module on the given cover. -/
theorem unitDimensions {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of K)) [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x]
    (𝒱 : X.TwoAffineOpenCover) :
    let _ := (baseToFunctionField x).toAlgebra
    let O := 𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)
    Module.finrank K O.H0 = 1 ∧ Module.finrank K O.H1 = genusFF K X.functionField := by
  obtain ⟨a, b, _⟩ := 𝒱.exists_sectionsOf_unit_equiv_structureSheafSections x
  obtain ⟨_, _, zero, one⟩ := finite_H0_H1_structureSheaf_of_isAlgClosed 𝒱 x
  exact ⟨a.finrank_eq.trans zero, b.finrank_eq.trans one⟩

theorem nontrivial_H0_sectionsOf_of_le_eulerChar_sub
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x]
    (M : X.Modules) (_hM : Scheme.Modules.IsInvertible M) (𝒱 : X.TwoAffineOpenCover)
    (h : (Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H1 : ℤ)
        ≤ ((Module.finrank K (𝒱.sectionsOf x M).H0 : ℤ) - Module.finrank K (𝒱.sectionsOf x M).H1)
          - ((Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf :
            X.Modules)).H0 : ℤ)
              - Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf :
                X.Modules)).H1)) :
    Nontrivial (𝒱.sectionsOf x M).H0 := by
  have one := (unitDimensions x 𝒱).1
  exact Module.nontrivial_of_finrank_pos (R := K) (by omega)

end AlgebraicGeometry.Scheme.Modules.IsInvertible
