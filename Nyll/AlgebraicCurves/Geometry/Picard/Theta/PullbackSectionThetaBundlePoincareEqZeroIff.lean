/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PullbackSectionThetaBundleEqZeroIff
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicallyTrivialTwistCohomology
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveGeometricFibreRiemannRochImpEq
public import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.SubsingletonH1FinrankH0FibrePoincareTensorSectionTwist

/-! # The theta vanishing criterion on rational Picard points -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AlgebraicCurve hiding genus

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve

theorem exists_pullbackSection_thetaBundle_poincare_eq_zero_iff
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (J : RelativePic0Designation k c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) J)
    (_hsm : Smooth J.toBase) (hpr : IsProper J.toBase)
    (g : ℕ)
    (hg : ∀ (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ C)
      (_ : e.hom ≫ c = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (hg₁ : 1 ≤ g) (r : ℕ) (hr : 2 * g ≤ r) :
    ∃ θ : 𝟙_ J.P.Modules ⟶ thetaBundle c ε J.toBase h.poincare r (r + 1 - g),
      ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk J.toBase,
        Scheme.Modules.pullbackUnitHom x.left θ = 0 ↔
          ∀ 𝒲 : (pullback (pullback.snd c J.toBase) x.left).TwoAffineOpenCover,
            Nontrivial (𝒲.sectionsOf (fibreAt c J.toBase x.left)
              (fibreModule c J.toBase x.left (h.poincare.L ⊗ sectionTwist c ε J.toBase (g -
                1)))).H0 := by
  have : LocallyOfFiniteType J.toBase := by
    have : IsProper J.toBase := hpr
    infer_instance
  have ranks := subsingleton_H1_and_finrank_H0_fibre_poincare_tensor_sectionTwist k c ε J h g
    (forall_geometricFibre_riemannRoch_imp_eq_of_isAlgClosed k c ε (h𝔉 r).choose g hg)
    r (hr.trans (Nat.le_succ r))
  have size : g - 1 + (r + 1 - g) = r := by omega
  exact (exists_pullbackSection_thetaBundle_eq_zero_iff k c ε h𝔉 h.poincare
    r (r + 1 - g) (g - 1) size ranks).imp fun _ vanishes x => vanishes k x.left

end AlgebraicGeometry.RelPicard
