/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIsoPointDifferenceModule
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalencePointDifference
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralAlgClosed
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Numerical criterion for algebraic equivalence on a curve -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open MonoidalCategory AlgebraicCurve

theorem isAlgEquivZero_iff_eulerChar_sectionsOf_eq
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x]
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) (𝒱 : X.TwoAffineOpenCover) :
    IsAlgEquivZero x M ↔
      (Module.finrank K (𝒱.sectionsOf x M).H0 : ℤ) - Module.finrank K (𝒱.sectionsOf x M).H1 =
        (Module.finrank K (𝒱.sectionsOf x (𝟙_ X.Modules)).H0 : ℤ) -
          Module.finrank K (𝒱.sectionsOf x (𝟙_ X.Modules)).H1 := by
  refine ⟨IsAlgEquivZero.eulerNumber_eq x 𝒱 hM, fun degree => ?_⟩
  have : GeometricallyIntegral x := geometricallyIntegral_of_isAlgClosed x
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace x
  obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
    isOpen_univ.isLocallyClosed
  let ε := (pointEquivClosedPoint x).symm ⟨z, hz⟩
  obtain ⟨P, ⟨e⟩⟩ := points_of_eulerNumber_eq ε 𝒱 hM degree
  exact IsAlgEquivZero.of_iso_pointsSubBasepoint ε P e

end AlgebraicGeometry.RelPicard

end
