/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.RegularLocal.RegularLocalRingQuotientNonZeroDivisorAscent
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.SubsingletonH1FinrankH0FibrePoincareTensorSectionTwist
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.InvertibleThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.TranslateThetaBundleTensorIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaSectionNeZeroStabilizerTrivial
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.IsFrameOnTensorPowThree
public import Nyll.SchemeTheory.Modules.Frames.ProjectivePresentationFromFrames
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.ProjPresentationFiniteToProjPullbackSectionEqZeroIff
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.SubsingletonHSuccTensorPow
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerIsomorphisms
public import Nyll.SchemeTheory.Modules.FiniteType.FiniteBySections
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.EquivModulesIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.InvertibleTensorPow
public import Nyll.AlgebraicCurves.Geometry.Curves.IsIntegralSmooth
public import Nyll.AlgebraicCurves.Geometry.Picard.IsFiniteToBaseGeometricFibreGenusEqZero
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveGeometricFibreRiemannRochImpEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.FiniteBySectionsFinite
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.SubsingletonHSucc
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.QuasicoherentModules

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup

/-! # Choosing a theta power with a finite presentation and vanishing first cohomology -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AlgebraicCurve hiding genus

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve
open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem acyclicMultiple {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules) (inv : Scheme.Modules.IsInvertible L)
    (d : ℕ) (finite : (L.tensorPow d).FiniteBySections f) :
    ∃ n : ℕ, (L.tensorPow n).FiniteBySections f ∧
      ∀ W : X.OrderedAffineCover,
        Subsingleton
          ((AlgebraicGeometry.Scheme.Modules.toOModulePresheaf f (L.tensorPow n)).HSucc W 0) := by
  obtain ⟨N, presentation, isFinite⟩ := finite
  obtain ⟨m, bound⟩ := Scheme.Modules.exists_forall_subsingleton_HSucc_tensorPow_of_isFinite_toProj
    k f (L.tensorPow d) (inv.tensorPow d) N presentation isFinite
  let a := max 1 m
  have pos : 0 < a := le_max_left 1 m
  obtain ⟨e⟩ := Scheme.Modules.nonempty_tensorPow_mul_iso L d a
  have hd : (L.tensorPow d).FiniteBySections f := ⟨N, presentation, isFinite⟩
  refine ⟨d * a, (hd.tensorPow pos).of_iso e.symm, ?_⟩
  intro W
  have := bound a (le_max_right 1 m) W
  obtain ⟨-, compare, -⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso f e W
  exact (compare 0).some.toEquiv.subsingleton

theorem exists_finiteBySections_tensorPow_thetaBundle_of_isAlgClosed
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (J : RelativePic0Designation k c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) J)
    (hsm : Smooth J.toBase) (hpr : IsProper J.toBase) (hgc : GeometricallyConnected J.toBase)
    (g : ℕ)
    (hg : ∀ (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ C)
      (_ : e.hom ≫ c = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (r : ℕ) (hr : 2 * g ≤ r) :
    ∃ n : ℕ,
      Scheme.Modules.FiniteBySections
          ((thetaBundle c ε J.toBase h.poincare r (r + 1 - g)).tensorPow n) J.toBase ∧
        ∀ 𝒲 : J.P.OrderedAffineCover,
          Subsingleton
            ((AlgebraicGeometry.Scheme.Modules.toOModulePresheaf J.toBase
                ((thetaBundle c ε J.toBase h.poincare r (r + 1 - g)).tensorPow n)).HSucc 𝒲 0) := by
  have : IsProper J.toBase := hpr
  let L := thetaBundle c ε J.toBase h.poincare r (r + 1 - g)
  have genusOnFibres :=
    forall_geometricFibre_riemannRoch_imp_eq_of_isAlgClosed k c ε (h𝔉 r).choose g hg
  have inv : Scheme.Modules.IsInvertible L :=
    isInvertible_thetaBundle k c ε h𝔉 h.poincare r (r + 1 - g)
      (subsingleton_H1_and_finrank_H0_fibre_poincare_tensor_sectionTwist k c ε J h g
        genusOnFibres r (hr.trans (Nat.le_succ r)))
  by_cases zero : g = 0
  · subst g
    have : IsFinite J.toBase :=
      isFinite_toBase_of_geometricFibre_genus_eq_zero k c ε J h hpr genusOnFibres
    exact acyclicMultiple J.toBase L inv 1
      (Scheme.Modules.FiniteBySections.of_isFinite J.toBase _ (inv.tensorPow 1))
  let rep : RepresentsRelSubPic c ε (algEquivZeroGroupCut c ε).toSubPicCondition J := h
  let _ := rep.grpObj
  have := rep.isCommMonObj
  have : IsIntegral J.P :=
    isIntegral_of_smooth_of_geometricallyConnected k J.toBase hsm hgc
      (η[Over.mk J.toBase]).left (Over.w (η[Over.mk J.toBase]))
  apply acyclicMultiple J.toBase L inv 3
  obtain ⟨sectionθ, nonzero, stabilizer⟩ :=
    exists_thetaSection_ne_zero_and_stabilizer_trivial k c ε h𝔉 J h hsm hpr g hg
      (Nat.pos_of_ne_zero zero) r hr
  have square := nonempty_translate_thetaBundle_tensor_iso k c ε h𝔉 J h hpr g hg r hr
  obtain ⟨n, sections, opens, cover, frames⟩ :=
    Scheme.Modules.exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso
      k J.toBase L inv square sectionθ nonzero
  obtain ⟨presentation, -, -⟩ := Scheme.Modules.exists_projPresentation_of_iSup_eq_top
    J.toBase (L.tensorPow 3) n sections opens cover (fun j _ sub => frames j le_top sub)
  exact ⟨n, presentation,
    Scheme.Modules.ProjPresentation.isFinite_toProj_of_forall_pullbackSection_eq_zero_iff
      k J.toBase L inv square sectionθ stabilizer presentation⟩

end AlgebraicGeometry.RelPicard
