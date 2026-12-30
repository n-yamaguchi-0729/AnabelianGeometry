/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Sections.BidualEvaluation
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleCoeffIdealLeIdealZeroSchemeIdealEq
public import Nyll.SchemeTheory.Sheaves.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoEvAppTensorUnit
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.OfUnitSectionSectionDualApp

public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionRightUnitor

/-! # The ideal recovered from its inverse section

Evaluation at the inverse section restricts on the bidual image
to the original ideal inclusion. Invertibility makes that image
all of the bidual, so the two ranges coincide on every affine open.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open AlgebraicCurves.Geometry.Sheaves.Proofs
  Scheme_IdealSheafData_IsInvertible_zeroSchemeIdeal_invModuleSection.ZeroSchemeCanonMC

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

open AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (I : X.IdealSheafData)

theorem sectionDual_invModuleSection_toBidual (U : X.Opens) (m : Γ(I.module, U)) :
    (sectionDual I.invModuleSection).app U ((toBidual I.module).app U m) = I.moduleι.app U m := by
  change (MonoidalClosed.unitIsoSelf (𝟙_ X.Modules)).hom.app U
    (((MonoidalClosed.pre (MonoidalClosed.curry' I.moduleι)).app (𝟙_ X.Modules)).app U
      ((toBidual I.module).app U m)) = _
  rw [unitIsoSelf_hom_app, ihomEval_pre_app, toBidual_eval, MonoidalClosed.curry',
    ihomEval_curry_app]
  change I.moduleι.app U ((ρ_ I.module).hom.app U
    (tensorSections (M := 𝟙_ X.Modules) m (1 : Γ(X, U)))) = _
  rw [rightUnitor_hom_app_tensorSections, one_smul]

theorem ideal_le_coeffIdeal_invModuleSection (U : X.affineOpens) :
    I.ideal U ≤ coeffIdeal I.invModuleSection U.val := by
  intro x hx
  obtain ⟨m, rfl⟩ : x ∈ Set.range (I.moduleι.app U) :=
    (I.range_moduleIota_app_and_injective U).1.symm ▸
      (show x ∈ (I.ideal U : Set Γ(X, U)) from hx)
  exact (mem_coeffIdeal_iff_dual_image I.invModuleSection U.val _).mpr
    ⟨(toBidual I.module).app U.val m,
      congrArg (ofUnitSection U.val) (I.sectionDual_invModuleSection_toBidual U.val m)⟩

theorem le_zeroSchemeIdeal_invModuleSection (h : Scheme.Modules.IsInvertible I.invModule) :
    I ≤ zeroSchemeIdeal I.invModuleSection :=
  Scheme.IdealSheafData.le_def.mpr fun U =>
    (I.ideal_le_coeffIdeal_invModuleSection U).trans
      ((h.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq I.invModuleSection).1 U)

variable {I} in
theorem IsInvertible.zeroSchemeIdeal_invModuleSection (hI : I.IsInvertible) :
    zeroSchemeIdeal I.invModuleSection = I := by
  have : IsIso (toBidual I.module) := by
    rw [toBidual_eq]
    exact hI.isInvertible_module.isIso_ev_app_and_isIso_curry_braiding_ev.2
  refine le_antisymm (zeroSchemeIdeal_le fun U x hx => ?_)
    (I.le_zeroSchemeIdeal_invModuleSection hI.isInvertible_invModule)
  obtain ⟨t, rfl⟩ := (mem_coeffIdeal_iff_dual_image I.invModuleSection U.val x).mp hx
  obtain ⟨m, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso ((toBidual I.module).app U.val)).surjective t
  rw [I.sectionDual_invModuleSection_toBidual]
  have mem : I.moduleι.app U.val m ∈ Set.range (I.moduleι.app U) := ⟨m, rfl⟩
  rw [(I.range_moduleIota_app_and_injective U).1] at mem
  exact mem

end AlgebraicGeometry.Scheme.IdealSheafData
