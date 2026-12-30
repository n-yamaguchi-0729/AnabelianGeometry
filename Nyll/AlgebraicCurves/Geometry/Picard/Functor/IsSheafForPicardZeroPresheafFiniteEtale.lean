/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.IsSheafForPicardZeroPresheafFiniteFaithfullyFlat
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBijectiveAlgebraMapSectionsBaseChange

/-! # Descent of algebraically trivial classes for proper flat families -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve

theorem picardZeroSheafFor {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    [IsProper c] [Flat c] [LocallyOfFinitePresentation c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (.of R))) c) (B : Type u) [CommRing B] [Algebra R B]
    [Module.Finite R B] [Module.FaithfullyFlat R B] (T : Over (Spec (.of R))) :
    Presieve.IsSheafFor (relSubPicPresheaf c ε (algEquivZeroCut c ε))
      (Presieve.singleton ((Over.mapPullbackAdj (specMap R B)).counit.app T)) :=
  isSheafFor_relSubPicPresheaf_algEquivZeroCut_finite_faithfullyFlat_of_bijective_sections
    R c ε (bijective_sections_of_geometricallyIntegral c) B T

theorem isSheafFor_relSubPicPresheaf_algEquivZeroCut_finiteEtale_of_finiteMapData
    (R : Type u) [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (_h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (R' : Type u) [CommRing R'] [Algebra R R'] [Module.Finite R R'] [Algebra.Etale R R']
    [Module.FaithfullyFlat R R'] (T : Over (Spec (CommRingCat.of R))) :
    Presieve.IsSheafFor (relSubPicPresheaf c ε (algEquivZeroCut c ε))
      (Presieve.singleton ((Over.mapPullbackAdj (specMap R R')).counit.app T)) :=
  picardZeroSheafFor c ε R' T

end AlgebraicGeometry.RelPicard

end
