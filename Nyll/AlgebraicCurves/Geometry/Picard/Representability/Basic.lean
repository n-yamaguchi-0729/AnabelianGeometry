/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.IsSheafForPicardZeroPresheafFiniteEtale
public import Nyll.AlgebraicCurves.Geometry.Descent.FaithfullyFlatProperties

/-! # Descent of a proper relative Picard scheme -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve GoodReductionJacobian

theorem exists_representsRelSubPic_of_finite_etale_descent_of_finiteMapData
    (R : Type u) [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {C : Scheme.{u}} (c : C ⟶
      Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (_h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (R' : Type u) [CommRing R'] [Algebra R R'] [Module.Finite R R'] [Algebra.Etale R R']
    [Module.FaithfullyFlat R R']
    (D' : RelativePic0Designation R' (baseChange R c R'))
    (h' : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε)
      (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε)) D')
    (hsm : Smooth D'.toBase) (hpr : IsProper D'.toBase) (hgc : GeometricallyConnected D'.toBase)
    (haff : ∀ S : Finset D'.P, ∃ U : D'.P.Opens, IsAffineOpen U ∧ ∀ x ∈ S, x ∈ U) :
    ∃ D : RelativePic0Designation R c,
      Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) ∧
        Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase ∧
        ∃ e : pullback D.toBase (specMap R R') ≅ D'.P,
          e.hom ≫ D'.toBase = pullback.snd D.toBase (specMap R R') := by
  obtain ⟨D, universal, i, square⟩ := BaseChange.descendPointed c ε R' h'
    (picardZeroSheafFor c ε R') (DescentAction.effective_of_finiteEtale R R' _ haff)
  have properties := smooth_isProper_geometricallyConnected_of_faithfullyFlat_baseChange
    R R' D.toBase D'.toBase hsm hpr hgc i square
  exact ⟨D, ⟨universal⟩, properties.1, properties.2.1, properties.2.2, i, square⟩

end AlgebraicGeometry.RelPicard

end
