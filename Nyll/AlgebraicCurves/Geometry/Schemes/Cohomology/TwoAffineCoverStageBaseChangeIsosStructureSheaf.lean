/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverBaseChangeIsosStructureSheaf
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf


/-!
# The section rings at a later affine stage

The transition between stages is itself cartesian. Use the Stacks pushout
for this square directly, including for the intersection of the two charts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

universe u

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf
namespace AlgebraicGeometry.RelPicard.LFP.StageTransport

theorem exists_transportAlgEquiv {Y Y' : Scheme.{u}} (φ : Y' ⟶ Y) [IsIso φ]
    {W : Y.Opens} {W' : Y'.Opens} (hW : φ ⁻¹ᵁ W = W')
    {S : Type u} [CommRing S] (p : Y ⟶ Spec (.of S)) (p' : Y' ⟶ Spec (.of S))
    (hφ : φ ≫ p = p') :
    let := algebraOfHom p W
    let := algebraOfHom p' W'
    ∃ τ : Γ(Y, W) ≃ₐ[S] Γ(Y', W'), ∀ t, τ t = (φ.appLE W W' hW.ge).hom t := by
  subst W'
  subst p'
  intro source target
  have : IsIso (φ.appLE W (φ ⁻¹ᵁ W) le_rfl) := by
    rw [Scheme.Hom.appLE_eq_app]
    infer_instance
  let i := asIso (φ.appLE W (φ ⁻¹ᵁ W) le_rfl)
  refine ⟨AlgEquiv.ofCommutes (e := i.commRingCatIsoToRingEquiv) ?_, fun _ => rfl⟩
  exact fun a => ConcreteCategory.congr_hom (φ.sectionsRingMap_comp p (V := W) le_rfl) a

end AlgebraicGeometry.RelPicard.LFP.StageTransport
end Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf
end AlgebraicCurves.Geometry.Schemes.Proofs

namespace AlgebraicGeometry

theorem Scheme.Hom.chart_tensor_equiv
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (f : Y ⟶ X) (p : X ⟶ Spec (.of A)) (q : Y ⟶ Spec (.of B))
    (square : IsPullback f q p (specMap A B))
    (U : X.Opens) (aff : IsAffineOpen U) (V : Y.Opens) (h : f ⁻¹ᵁ U = V) :
    let := algebraOfHom p U
    let := algebraOfHom q V
    ∃ e : B ⊗[A] Γ(X, U) ≃ₐ[B] Γ(Y, V),
      ∀ s, e (1 ⊗ₜ[A] s) = (f.appLE U V h.ge).hom s := by
  subst V
  intro source target
  let W := f ⁻¹ᵁ U
  let : Algebra Γ(X, U) Γ(Y, W) := (f.appLE U W le_rfl).hom.toAlgebra
  let : Algebra A Γ(Y, W) := ((algebraMap B Γ(Y, W)).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B Γ(Y, W) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A Γ(X, U) Γ(Y, W) :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (affineChartPullback_scalar p q f square.w U W le_rfl a).symm
  have : Algebra.IsPushout A B Γ(X, U) Γ(Y, W) :=
    (Scheme.Hom.isAffineOpen_preimage_and_isPushout_of_isPullback p q f square U aff).2
  refine ⟨Algebra.IsPushout.equiv A B Γ(X, U) Γ(Y, W), fun s => ?_⟩
  simpa only [map_one, one_mul] using!
    (Algebra.IsPushout.equiv_tmul A B Γ(X, U) Γ(Y, W) 1 s)

theorem RelPicard.exists_algEquiv_sections_stage_baseChange_of_isAffineOpen
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    (A₀ A' : Type u) [CommRing A₀] [CommRing A'] [Algebra R A₀] [Algebra R A'] [Algebra A₀ A']
      [IsScalarTower R A₀ A']
    (U : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A₀)).Opens) (hU : IsAffineOpen U)
    (U' : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A')).Opens)
    (hU' : RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A'))
      ⁻¹ᵁ U = U') :
    let _ : Algebra A₀ Γ(Limits.pullback c
        (Scheme.TwoAffineOpenCover.specMap R A₀), U) :=
      Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A₀)) U
    let _ : Algebra A' Γ(Limits.pullback c
        (Scheme.TwoAffineOpenCover.specMap R A'), U') :=
      Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A')) U'
    ∃ e : (A' ⊗[A₀] Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A₀), U)) ≃ₐ[A']
        Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A'), U'),
      ∀ s, e ((1 : A') ⊗ₜ[A₀] s) =
        ((RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀
          A'))).appLE U U' hU'.ge).hom s := by
  exact Scheme.Hom.chart_tensor_equiv (A := A₀) (B := A') _ _ _
    (RelPicard.isPullback_baseChangeSnd c
      (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A'))) U hU U' hU'

theorem
    Scheme.TwoAffineOpenCover.exists_stage_baseChangeIsos_structureSheaf
    {R : Type u} [CommRing R] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec (.of R))
    (A₀ A' : Type u) [CommRing A₀] [CommRing A'] [Algebra R A₀] [Algebra R A'] [Algebra A₀ A']
      [IsScalarTower R A₀ A'] :
    ∃ (e0 : (A' ⊗[A₀] ((𝒱.pullback c A₀).cover (Limits.pullback.snd c
      (Scheme.TwoAffineOpenCover.specMap R A₀))).A0) ≃ₐ[A']
          ((𝒱.pullback c A').cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
            A'))).A0)
      (e1 : (A' ⊗[A₀] ((𝒱.pullback c A₀).cover (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R A₀))).A1) ≃ₐ[A']
          ((𝒱.pullback c A').cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
            A'))).A1)
      (e01 : (A' ⊗[A₀] ((𝒱.pullback c A₀).cover (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R A₀))).A01) ≃ₐ[A']
          ((𝒱.pullback c A').cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
            A'))).A01),
      (∀ s, e0 ((1 : A') ⊗ₜ[A₀] s) = ((RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R
        (IsScalarTower.toAlgHom R A₀ A'))).appLE ((𝒱.pullback c A₀).U0)
          ((𝒱.pullback c A').U0) (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U0 𝒱 c
            (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A'))).ge).hom s) ∧
      (∀ s, e1 ((1 : A') ⊗ₜ[A₀] s) = ((RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R
        (IsScalarTower.toAlgHom R A₀ A'))).appLE ((𝒱.pullback c A₀).U1)
          ((𝒱.pullback c A').U1) (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U1 𝒱 c
            (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A'))).ge).hom s) ∧
      (∀ s, e01 ((1 : A') ⊗ₜ[A₀] s) =
        ((RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀
          A'))).appLE ((𝒱.pullback c A₀).U0 ⊓ (𝒱.pullback c A₀).U1)
          ((𝒱.pullback c A').U0 ⊓ (𝒱.pullback c A').U1)
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_inf 𝒱 c (RelPicard.LFP.stageHom R
              (IsScalarTower.toAlgHom R A₀ A'))).ge).hom s) := by
  let ψ := RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A')
  have chart := RelPicard.exists_algEquiv_sections_stage_baseChange_of_isAffineOpen c A₀ A'
  obtain ⟨left, hl⟩ := chart _ (𝒱.pullback c A₀).isAffineOpen_U0 _ (baseChangeSnd_preimage_U0 𝒱 c ψ)
  obtain ⟨right, hr⟩ :=
    chart _ (𝒱.pullback c A₀).isAffineOpen_U1 _ (baseChangeSnd_preimage_U1 𝒱 c ψ)
  obtain ⟨both, hb⟩ :=
    chart _ (𝒱.pullback c A₀).isAffineOpen_inf _ (baseChangeSnd_preimage_inf 𝒱 c ψ)
  exact ⟨left, right, both, hl, hr, hb⟩

end AlgebraicGeometry

attribute [-instance]
  AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField
  AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd
  AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst
  AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one
  AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field
  AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp]
  AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe
  AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe
  AlgebraicGeometry.RelPicard.BaseChange.restrict_P
  AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq
  AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec
  GoodReductionJacobian.schemeHomOverComp_coe
  NeronModelInfra.schemeHomOverEquivOverHom_apply
  GoodReductionJacobian.RelativeGroupLaw.mk.sizeOf_spec
  NeronModelInfra.schemeHomOverEquivOverHom_symm_apply
  NeronModelInfra.overHomToSchemeHomOver_coe
  GoodReductionJacobian.RelativeGroupLaw.mk.injEq
  NeronModelInfra.overHomToSchemeHomOver_schemeHomOverToOverHom
  NeronModelInfra.schemeHomOverToOverHom_left
  NeronModelInfra.schemeHomOverToOverHom_overHomToSchemeHomOver
  AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk
  AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe
  AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd
  AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst
