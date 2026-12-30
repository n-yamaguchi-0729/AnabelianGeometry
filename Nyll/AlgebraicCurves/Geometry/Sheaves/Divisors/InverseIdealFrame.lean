/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealInvModuleSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIsoInvModuleZeroSchemeIdeal
public import Nyll.SchemeTheory.Divisors.LocalComplement
public import Nyll.SchemeTheory.Modules.Invertible.UnitAutomorphisms

/-! # Canonical trivialization of the inverse ideal on the complement of its support -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

private theorem invModuleSection_comp_eqToIso
    {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J) :
    I.invModuleSection ≫
      (eqToIso (congrArg (fun D : X.IdealSheafData => D.invModule) h)).hom =
        J.invModuleSection := by
  subst J
  exact Category.comp_id _

/-- Pull back a Cartier inverse ideal with its distinguished section. The target is
the actual inverse ideal of the pulled-back divisor. -/
theorem exists_invModuleIso_pullback_preserving_section
    {X Y : Scheme.{u}} (f : Y ⟶ X)
    {I : X.IdealSheafData} (hI : I.IsInvertible)
    {J : Y.IdealSheafData} (hJ : J.IsInvertible) (h : I.comap f = J) :
    ∃ e : (Scheme.Modules.pullback f).obj I.invModule ≅ J.invModule,
      pullbackUnitHom f I.invModuleSection ≫ e.hom = J.invModuleSection := by
  let s := pullbackUnitHom f I.invModuleSection
  have hZ : zeroSchemeIdeal s = J := by
    change zeroSchemeIdeal (pullbackUnitHom f I.invModuleSection) = J
    rw [← hI.isInvertible_invModule.comap_zeroSchemeIdeal f I.invModuleSection,
      hI.zeroSchemeIdeal_invModuleSection, h]
  have hZinv : (zeroSchemeIdeal s).IsInvertible := hZ.symm ▸ hJ
  obtain ⟨e, he⟩ :=
    (hI.isInvertible_invModule.pullback f).exists_iso_invModule_zeroSchemeIdeal s hZinv
  refine ⟨e ≪≫ eqToIso (congrArg (fun D : Y.IdealSheafData => D.invModule) hZ), ?_⟩
  change s ≫ e.hom ≫ (eqToIso (congrArg (fun D : Y.IdealSheafData => D.invModule) hZ)).hom = _
  rw [← Category.assoc, he]
  exact invModuleSection_comp_eqToIso hZ

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_IdealSheafData_IsInvertible_zeroSchemeIdeal_invModuleSection.ZeroSchemeCanonMC in
private theorem top_invModuleSection_eq_topInvModuleIso_inv (X : Scheme.{u}) :
    (⊤ : X.IdealSheafData).invModuleSection =
      (Scheme.IdealSheafData.topInvModuleIso (X := X)).inv := by
  have hι : (Scheme.IdealSheafData.topModuleIso (X := X)).hom =
      (⊤ : X.IdealSheafData).moduleι := by
    rw [Scheme.IdealSheafData.topModuleIso, Iso.trans_hom,
      kernelZeroIsoSource_hom, kernelIsoOfEq_hom_comp_ι]
    rfl
  change MonoidalClosed.curry' (⊤ : X.IdealSheafData).moduleι =
    (MonoidalClosed.unitIsoSelf (𝟙_ X.Modules)).inv ≫
      (MonoidalClosed.pre (Scheme.IdealSheafData.topModuleIso (X := X)).hom).app (𝟙_ X.Modules)
  rw [hι, unitIsoSelf_inv, MonoidalClosed.curry_pre_app, MonoidalClosed.curry',
    unitors_equal, rightUnitor_naturality]

/-- Away from an effective Cartier divisor, its distinguished section furnishes
the actual trivialization of the inverse ideal. -/
theorem isIso_pullback_invModuleSection_of_avoids_support
    {X Y : Scheme.{u}} (f : Y ⟶ X) {I : X.IdealSheafData} (hI : I.IsInvertible)
    (hf : ∀ y : Y, f y ∉ I.support) :
    IsIso (pullbackUnitHom f I.invModuleSection) := by
  have h : I.comap f = ⊤ := (Scheme.IdealSheafData.support_eq_bot_iff (I.comap f)).mp (by
    rw [Scheme.IdealSheafData.support_comap]
    ext y
    change f y ∈ I.support ↔ False
    exact ⟨hf y, False.elim⟩)
  obtain ⟨e, he⟩ := exists_invModuleIso_pullback_preserving_section f hI
    Scheme.IdealSheafData.isInvertible_top h
  have : IsIso (pullbackUnitHom f I.invModuleSection ≫ e.hom) := by
    rw [he, top_invModuleSection_eq_topInvModuleIso_inv]
    infer_instance
  exact IsIso.of_isIso_comp_right _ e.hom

/-- The canonical frame on the complement sends the distinguished section to one. -/
def invModuleSupportComplementTrivialization
    {X : Scheme.{u}} (I : X.IdealSheafData) (hI : I.IsInvertible) :
    (Scheme.Modules.pullback I.supportComplement.ι).obj I.invModule ≅
      𝟙_ I.supportComplement.toScheme.Modules := by
  letI := isIso_pullback_invModuleSection_of_avoids_support I.supportComplement.ι hI
    (fun x => (I.mem_supportComplement (I.supportComplement.ι x)).mp x.property)
  exact (asIso (pullbackUnitHom I.supportComplement.ι I.invModuleSection)).symm

/-- Read a global inverse-ideal section as a regular function on the original
complement, in the canonical frame. Apply this to a power of the ideal of
the distinguished marked section to obtain the bounded-pole coordinate. -/
def invModuleFunctionOnSupportComplement
    {X : Scheme.{u}} (I : X.IdealSheafData) (hI : I.IsInvertible)
    (s : 𝟙_ X.Modules ⟶ I.invModule) : Γ(I.supportComplement.toScheme, ⊤) :=
  unitEndValue _ (End.of (pullbackUnitHom I.supportComplement.ι s ≫
    (invModuleSupportComplementTrivialization I hI).hom))

@[simp] theorem invModuleFunctionOnSupportComplement_canonicalSection
    {X : Scheme.{u}} (I : X.IdealSheafData) (hI : I.IsInvertible) :
    invModuleFunctionOnSupportComplement I hI I.invModuleSection = 1 := by
  unfold invModuleFunctionOnSupportComplement
  have h : pullbackUnitHom I.supportComplement.ι I.invModuleSection ≫
      (invModuleSupportComplementTrivialization I hI).hom = 𝟙 _ := by
    exact (invModuleSupportComplementTrivialization I hI).inv_hom_id
  rw [h]
  rfl

end AlgebraicGeometry.Scheme.Modules
