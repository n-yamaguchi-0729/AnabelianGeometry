/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.LinearEquivSectionsBaseChange
public import Mathlib.Util.WithWeakNamespace

import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverSectionsOfBaseChangeEquiv
public import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleSectionsBaseChange
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange

/-! # Module sections over a change of affine stage

Apply the Stacks affine comparison on the stage square itself. On generators
both chart compatibilities are the restriction identity for pullback sections.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct Opposite

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

private theorem sections_at_preimage
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {X Y : Scheme.{u}}
    (p : Y ⟶ X) (c : X ⟶ Spec (.of R)) (d : Y ⟶ Spec (.of A))
    (square : IsPullback p d c (specMap R A)) (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (aff : IsAffineOpen U) {V : Y.Opens} (h : p ⁻¹ᵁ U = V) :
    let := moduleSectionsOfHom c M U
    let := moduleSectionsOfHom d ((Scheme.Modules.pullback p).obj M) V
    ∃ e : A ⊗[R] Γ(M, U) ≃ₗ[A] Γ((Scheme.Modules.pullback p).obj M, V),
      (∀ m, e (1 ⊗ₜ[R] m) =
        ((Scheme.Modules.pullback p).obj M).presheaf.map (homOfLE h.ge).op
          (Stacks.Cech.pullbackSections p M U m)) ∧
      ∀ (s : Γ(X, U)) (m : Γ(M, U)), e (1 ⊗ₜ[R] (s • m)) =
        (p.appLE U V h.ge).hom s • e (1 ⊗ₜ[R] m) := by
  subst V
  intro original pulled
  obtain ⟨e, he⟩ := Scheme.Modules.sections_of_cartesian_square c d p square M U aff
  refine ⟨e, fun m => ?_, fun s m => ?_⟩
  · rw [he]
    let N := (Scheme.Modules.pullback p).obj M
    exact (ConcreteCategory.congr_hom (N.presheaf.map_id (Opposite.op (p ⁻¹ᵁ U)))
      (Stacks.Cech.pullbackSections p M U m)).symm
  · rw [he, he, Scheme.Hom.appLE_eq_app]
    exact Stacks.Cech.pullbackSections_smul p M U s m

theorem restrict_preimage
    {X Y : Scheme.{u}} (p : Y ⟶ X) (M : X.Modules)
    {U V : X.Opens} {U' V' : Y.Opens}
    (inc : V ≤ U) (inc' : V' ≤ U') (hu : p ⁻¹ᵁ U = U') (hv : p ⁻¹ᵁ V = V')
    (m : Γ(M, U)) :
    let N := (Scheme.Modules.pullback p).obj M
    N.presheaf.map (homOfLE hv.ge).op (Stacks.Cech.pullbackSections p M V
      (M.presheaf.map (homOfLE inc).op m)) =
      N.presheaf.map (homOfLE inc').op
        (N.presheaf.map (homOfLE hu.ge).op (Stacks.Cech.pullbackSections p M U m)) := by
  intro N
  conv_rhs => rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp]
  exact Stacks.Cech.pullbackSections_restr p M inc (inc'.trans hu.ge) hv.ge m

theorem exists_stage_sectionsOf_baseChange_equiv_of_locallyTrivial
    {R : Type u} [CommRing R] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec (.of R))
    (A₀ A' : Type u) [CommRing A₀] [CommRing A'] [Algebra R A₀] [Algebra R A'] [Algebra A₀ A']
      [IsScalarTower R A₀ A']
    (M : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A₀)).Modules)
    (htriv : ∀ x, ∃ (V : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A₀)).Opens), x
      ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit
        V.toScheme.ringCatSheaf)) :
    ∃ (e0 : A' ⊗[A₀] ((𝒱.pullback c A₀).sectionsOf (Limits.pullback.snd c
      (Scheme.TwoAffineOpenCover.specMap R A₀)) M).M0 ≃ₗ[A']
          ((𝒱.pullback c A').sectionsOf (Limits.pullback.snd c
            (Scheme.TwoAffineOpenCover.specMap R A'))
            ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R
              (IsScalarTower.toAlgHom R A₀ A')))).obj M)).M0)
      (e1 : A' ⊗[A₀] ((𝒱.pullback c A₀).sectionsOf (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R A₀)) M).M1 ≃ₗ[A']
          ((𝒱.pullback c A').sectionsOf (Limits.pullback.snd c
            (Scheme.TwoAffineOpenCover.specMap R A'))
            ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R
              (IsScalarTower.toAlgHom R A₀ A')))).obj M)).M1)
      (e01 : A' ⊗[A₀] ((𝒱.pullback c A₀).sectionsOf (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R A₀)) M).M01 ≃ₗ[A']
          ((𝒱.pullback c A').sectionsOf (Limits.pullback.snd c
            (Scheme.TwoAffineOpenCover.specMap R A'))
            ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R
              (IsScalarTower.toAlgHom R A₀ A')))).obj M)).M01),
      (∀ x, e01 ((((𝒱.pullback c A₀).sectionsOf (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R A₀)) M).r0.baseChange A') x) =
        ((𝒱.pullback c A').sectionsOf (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap
          R A'))
            ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R
              (IsScalarTower.toAlgHom R A₀ A')))).obj M)).r0 (e0 x)) ∧
      (∀ x, e01 ((((𝒱.pullback c A₀).sectionsOf (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R A₀)) M).r1.baseChange A') x) =
        ((𝒱.pullback c A').sectionsOf (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap
          R A'))
            ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R
              (IsScalarTower.toAlgHom R A₀ A')))).obj M)).r1 (e1 x)) ∧
      (∀ m, e0 ((1 : A') ⊗ₜ[A₀] m) =
        ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R
          (IsScalarTower.toAlgHom R A₀ A')))).obj M).presheaf.map
          (homOfLE (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U0 𝒱 c
            (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A'))).ge).op
          ((((Scheme.Modules.pullbackPushforwardAdjunction (RelPicard.baseChangeSnd c
            (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A')))).unit.app M).app
            ((𝒱.pullback c A₀).U0)).hom m)) ∧
      (∀ m, e1 ((1 : A') ⊗ₜ[A₀] m) =
        ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R
          (IsScalarTower.toAlgHom R A₀ A')))).obj M).presheaf.map
          (homOfLE (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U1 𝒱 c
            (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A'))).ge).op
          ((((Scheme.Modules.pullbackPushforwardAdjunction (RelPicard.baseChangeSnd c
            (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A')))).unit.app M).app
            ((𝒱.pullback c A₀).U1)).hom m)) ∧
      (∀ m, e01 ((1 : A') ⊗ₜ[A₀] m) =
        ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R
          (IsScalarTower.toAlgHom R A₀ A')))).obj M).presheaf.map
          (homOfLE (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_inf 𝒱 c
            (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A'))).ge).op
          ((((Scheme.Modules.pullbackPushforwardAdjunction (RelPicard.baseChangeSnd c
            (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A')))).unit.app M).app
            ((𝒱.pullback c A₀).U0 ⊓ (𝒱.pullback c A₀).U1)).hom m)) ∧
      (∀ (s : ((𝒱.pullback c A₀).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap
        R A₀))).A0)
          (m : ((𝒱.pullback c A₀).sectionsOf (Limits.pullback.snd c
            (Scheme.TwoAffineOpenCover.specMap R A₀)) M).M0),
        e0 ((1 : A') ⊗ₜ[A₀] (s • m)) =
          (show ((𝒱.pullback c A').cover (Limits.pullback.snd c
            (Scheme.TwoAffineOpenCover.specMap R A'))).A0 from
            ((RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀
              A'))).appLE ((𝒱.pullback c A₀).U0)
              ((𝒱.pullback c A').U0) (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U0 𝒱 c
                (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A'))).ge).hom s) •
            e0 ((1 : A') ⊗ₜ[A₀] m)) ∧
      (∀ (s : ((𝒱.pullback c A₀).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap
        R A₀))).A1)
          (m : ((𝒱.pullback c A₀).sectionsOf (Limits.pullback.snd c
            (Scheme.TwoAffineOpenCover.specMap R A₀)) M).M1),
        e1 ((1 : A') ⊗ₜ[A₀] (s • m)) =
          (show ((𝒱.pullback c A').cover (Limits.pullback.snd c
            (Scheme.TwoAffineOpenCover.specMap R A'))).A1 from
            ((RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀
              A'))).appLE ((𝒱.pullback c A₀).U1)
              ((𝒱.pullback c A').U1) (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U1 𝒱 c
                (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A'))).ge).hom s) •
            e1 ((1 : A') ⊗ₜ[A₀] m)) ∧
      (∀ (s : ((𝒱.pullback c A₀).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap
        R A₀))).A01)
          (m : ((𝒱.pullback c A₀).sectionsOf (Limits.pullback.snd c
            (Scheme.TwoAffineOpenCover.specMap R A₀)) M).M01),
        e01 ((1 : A') ⊗ₜ[A₀] (s • m)) =
          (show ((𝒱.pullback c A').cover (Limits.pullback.snd c
            (Scheme.TwoAffineOpenCover.specMap R A'))).A01 from
            ((RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀
              A'))).appLE
              ((𝒱.pullback c A₀).U0 ⊓ (𝒱.pullback c A₀).U1) ((𝒱.pullback c A').U0 ⊓ (𝒱.pullback
                c A').U1)
              (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_inf 𝒱 c (RelPicard.LFP.stageHom
                R (IsScalarTower.toAlgHom R A₀ A'))).ge).hom s) •
            e01 ((1 : A') ⊗ₜ[A₀] m)) := by
  let ψ := RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A')
  let p := RelPicard.baseChangeSnd c ψ
  let d := Limits.pullback.snd c (specMap R A₀)
  let d' := Limits.pullback.snd c (specMap R A')
  let S := (𝒱.pullback c A₀).sectionsOf d M
  let T := (𝒱.pullback c A').sectionsOf d' ((Scheme.Modules.pullback p).obj M)
  have square : IsPullback p d' d (specMap A₀ A') := RelPicard.isPullback_baseChangeSnd c ψ
  have : M.IsQuasicoherent := M.isQuasicoherent_of_locallyTrivial htriv
  have l := baseChangeSnd_preimage_U0 𝒱 c ψ
  have r := baseChangeSnd_preimage_U1 𝒱 c ψ
  have b := baseChangeSnd_preimage_inf 𝒱 c ψ
  obtain ⟨left, hl, sl⟩ := sections_at_preimage p d d' square M (𝒱.pullback c A₀).isAffineOpen_U0 l
  obtain ⟨right, hr, sr⟩ := sections_at_preimage p d d' square M (𝒱.pullback c A₀).isAffineOpen_U1 r
  obtain ⟨both, hb, sb⟩ := sections_at_preimage p d d' square M (𝒱.pullback c A₀).isAffineOpen_inf b
  refine ⟨left, right, both, extension_square S.r0 T.r0 left both ?_,
    extension_square S.r1 T.r1 right both ?_, hl, hr, hb, sl, sr, sb⟩
  · intro m
    erw [hb, hl]
    exact restrict_preimage p M inf_le_left inf_le_left l b m
  · intro m
    erw [hb, hr]
    exact restrict_preimage p M inf_le_right inf_le_right r b m

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
