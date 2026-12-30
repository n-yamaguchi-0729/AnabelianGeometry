/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicallyTrivialTwistCohomology
public import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.SubsingletonH1FinrankH0FibrePoincareTensorSectionTwistAlgClosed

/-! # Poincaré twist ranks on all fibres -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian AlgebraicCurve MonoidalCategory

theorem subsingleton_H1_and_finrank_H0_fibre_poincare_tensor_sectionTwist
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (r : ℕ) (hr : 2 * g ≤ r + 1) :
    ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ D.P)
      (𝒲 : (pullback (pullback.snd c D.toBase) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c D.toBase s)
          (fibreModule c D.toBase s (h.poincare.L ⊗ sectionTwist c ε D.toBase r))).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c D.toBase s)
          (fibreModule c D.toBase s (h.poincare.L ⊗ sectionTwist c ε D.toBase r))).H0 =
          r + 1 - g :=
  subsingleton_H1_and_finrank_H0_fibre_tensor_sectionTwist_of_fibrewiseAlgEquivZero
    R c ε g hg h.poincare h.poincare_mem r hr

end AlgebraicGeometry.RelPicard

end
