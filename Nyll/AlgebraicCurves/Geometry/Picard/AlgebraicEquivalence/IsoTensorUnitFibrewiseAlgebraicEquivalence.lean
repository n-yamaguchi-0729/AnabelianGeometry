/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIsoTensorUnit
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIffEulerCharSectionsOfEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH1SectionsOfUnitEqFinrankH0EqOne
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison

/-! # Triviality of algebraically trivial bundles in genus zero -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open MonoidalCategory AlgebraicCurve

theorem nonempty_iso_tensorUnit_of_fibrewiseAlgEquivZero_of_genus_eq_zero
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = 0)
    (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (M : RigidifiedLineBundle c ε t) (hM : FibrewiseAlgEquivZero M) :
    Nonempty (M.L ≅ 𝟙_ (pullback c t).Modules) := by
  let p := pullback.snd c t
  have : IsIntegral (pullback c t) := GeometricallyIntegral.geometrically_isIntegral
    (f := c) t (pullback.fst c t) p (IsPullback.of_hasPullback c t)
  have : SmoothOfRelativeDimension 1 p := SmoothOfRelativeDimension.pullback_snd 1 c t
  obtain ⟨V⟩ := SmoothProperCurve.exists_twoAffineOpenCover_of_field K p
  obtain ⟨h₁, h₀⟩ :=
    Scheme.TwoAffineOpenCover.finrank_H1_sectionsOf_unit_eq_and_finrank_H0_eq_one K p 0 (hg K t) V
  have chi := (isAlgEquivZero_iff_eulerChar_sectionsOf_eq K p M.L M.isInvertible V).mp
    hM.overField
  obtain ⟨a, ha⟩ := nonzeroHom_of_positiveEuler p V M.L (by erw [chi, h₁, h₀]; omega)
  exact IsAlgEquivZero.nonempty_iso_tensorUnit_of_ne_zero p V M.isInvertible hM.overField a ha

end AlgebraicGeometry.RelPicard

end
