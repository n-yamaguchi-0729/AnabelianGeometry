/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.Algebra.Module.Submodule.Range

import Mathlib.RingTheory.Noetherian.Basic
import StacksFrontier.RingTheory.Rig.JacobianCramer

import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence
import Mathlib.RingTheory.Support

/-! # Ideal powers as subpresheaves and successive cokernels -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.OModulePresheaf

universe u

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
  (I : V.IdealSheafData) (F : OModulePresheaf π)

/-- The affine sections are modules over the quotient by the ideal. -/
def IdealAnnihilates : Prop :=
  ∀ U : V.affineOpens, ∀ a ∈ I.ideal U, ∀ x : F.obj U.val, a • x = 0

/-- Extend the ideals on affine opens to all opens by the defining closed immersion. -/
def idealSections (U : V.Opens) : Ideal Γ(V, U) :=
  RingHom.ker (I.subschemeι.app U).hom

private theorem mapped_sections {U W : V.Opens} (h : U ≤ W) :
    (idealSections I W).map (V.presheaf.map (homOfLE h).op).hom ≤ idealSections I U := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change (I.subschemeι.app U).hom ((V.presheaf.map (homOfLE h).op).hom x) = 0
  have zero : (I.subschemeι.app W).hom x = 0 := hx
  rw [← CommRingCat.comp_apply, I.subschemeι.naturality, CommRingCat.comp_apply, zero, map_zero]

theorem idealSections_pow_res (k : ℕ) {U U' : V.Opens} (h : U ≤ U') (a : Γ(V, U'))
    (ha : a ∈ idealSections I U' ^ k) :
    (V.presheaf.map (homOfLE h).op).hom a ∈ idealSections I U ^ k := by
  have hx := Ideal.mem_map_of_mem (V.presheaf.map (homOfLE h).op).hom ha
  rw [Ideal.map_pow] at hx
  exact pow_le_pow_left (mapped_sections I h) k hx

/-- The power filtration on one open, prior to restriction of scalars. -/
def level (k : ℕ) (U : V.Opens) : Submodule Γ(V, U) (F.obj U) :=
  idealSections I U ^ k • (⊤ : Submodule Γ(V, U) (F.obj U))

/-- Restrict the ideal filtration to scalars from the base. -/
def idealPowSub (k : ℕ) (U : V.Opens) : Submodule R (F.obj U) :=
  let := Scheme.TwoAffineOpenCover.algebraOfHom π U
  (level π I F k U).restrictScalars R

theorem idealPowSub_res (k : ℕ) {U U' : V.Opens} (h : U ≤ U') (x : F.obj U')
    (hx : x ∈ idealPowSub π I F k U') : F.res h x ∈ idealPowSub π I F k U := by
  let ρ := (V.presheaf.map (homOfLE h).op).hom
  let r : F.obj U' →ₛₗ[ρ] F.obj U :=
    { toFun := F.res h
      map_add' := map_add _
      map_smul' := F.res_smul h }
  have preserved : level π I F k U' ≤ (level π I F k U).comap r := by
    refine Submodule.smul_le.mpr fun a ha y _ => ?_
    apply Submodule.mem_comap.mpr
    rw [LinearMap.map_smulₛₗ]
    exact Submodule.smul_mem_smul (idealSections_pow_res I k h a ha) Submodule.mem_top
  exact preserved hx

/-- The presheaf of sections in the given power of the ideal. -/
def idealPow (k : ℕ) : OModulePresheaf π :=
  subpresheaf F (idealPowSub π I F k)
    (fun U a _ hx => (level π I F k U).smul_mem a hx) (idealPowSub_res π I F k)

theorem mem_idealPowSub_iff_of_affine (k : ℕ) (U : V.affineOpens) (x : F.obj U.val) :
    x ∈ idealPowSub π I F k U.val ↔ x ∈ I.ideal U ^ k • (⊤ : Submodule Γ(V,
      U.val) (F.obj U.val)) := by
  change x ∈ level π I F k U.val ↔ _
  rw [level, idealSections, I.ker_subschemeι_app U]

theorem idealPowSub_antitone {k k' : ℕ} (h : k ≤ k') (U : V.Opens) :
    idealPowSub π I F k' U ≤ idealPowSub π I F k U := by
  change level π I F k' U ≤ level π I F k U
  exact Submodule.smul_mono (Ideal.pow_le_pow_right h) le_rfl

/-- The structural map of the descending filtration, defined on every open. -/
def lowerPower (k : ℕ) : Hom (idealPow π I F (k + 1)) (idealPow π I F k) where
  app U := Submodule.inclusion (idealPowSub_antitone π I F k.le_succ U)
  app_smul _ _ _ := rfl
  naturality _ := LinearMap.ext fun _ => Subtype.ext rfl

/-- Successive quotient in the ideal filtration. -/
def idealPowQuot (k : ℕ) := coker (lowerPower π I F k)

/-- Short exact sequence for successive powers of the ideal. -/
def idealPowSES (k : ℕ) :
    AffSES (idealPow π I F (k + 1)) (idealPow π I F k) (idealPowQuot π I F k) :=
  (cokernelSequence (lowerPower π I F k) fun U =>
    Submodule.inclusion_injective (idealPowSub_antitone π I F k.le_succ U)).toAffSES

theorem isCoherent_idealPow [IsLocallyNoetherian V] (k : ℕ) (hFc : F.IsCoherent) :
    (idealPow π I F k).IsCoherent := by
  intro U
  have := hFc U
  have := IsLocallyNoetherian.component_noetherian U
  have : _root_.IsNoetherian Γ(V, U.val) (F.obj U.val) :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  exact Module.Finite.of_fg (IsNoetherian.noetherian (level π I F k U.val))

theorem isCoherent_idealPowQuot [IsLocallyNoetherian V] (k : ℕ) (hFc : F.IsCoherent) :
    (idealPowQuot π I F k).IsCoherent :=
  isCoherent_coker (lowerPower π I F k) (isCoherent_idealPow π I F k hFc)

theorem supportedIn_idealPowQuot (k : ℕ) {Y : Closeds V} (hFs : F.SupportedIn Y) :
    (idealPowQuot π I F k).SupportedIn Y := by
  intro U hU
  have := hFs U hU
  have : Subsingleton ((idealPow π I F k).obj U.val) :=
    Subtype.val_injective.subsingleton
  exact ((idealPowSES π I F k).surjective U).subsingleton

private theorem avoids_vanishing_locus (Y : Closeds V) (U : V.affineOpens) (f : Γ(V, U.val))
    (hf : f ∈ (Scheme.IdealSheafData.vanishingIdeal Y).ideal U) :
    ((V.basicOpen f : V.Opens) : Set V) ∩ Y = ∅ := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal] at hf
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hy⟩
  have member : x ∈ Set.range U.property.fromSpec.base :=
    U.property.range_fromSpec.symm ▸ V.basicOpen_le f hx
  obtain ⟨P, rfl⟩ := member
  have hp : P ∈ U.property.fromSpec ⁻¹ᵁ V.basicOpen f := hx
  rw [U.property.fromSpec_preimage_basicOpen] at hp
  exact (PrimeSpectrum.mem_basicOpen f P).mp hp
    ((PrimeSpectrum.mem_vanishingIdeal _ _).mp hf P (Set.mem_preimage.mpr hy))

theorem exists_idealPowSub_eq_bot [IsLocallyNoetherian V] (Y : Closeds V) (F : OModulePresheaf π)
    (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent)
    (hFs : F.SupportedIn Y) (U : V.affineOpens) :
    ∃ N : ℕ, idealPowSub π (Scheme.IdealSheafData.vanishingIdeal Y) F N U.val = ⊥ := by
  let J := Scheme.IdealSheafData.vanishingIdeal Y
  have := IsLocallyNoetherian.component_noetherian U
  have := hFc U
  have supp : Module.support Γ(V,
    U.val) (F.obj U.val) ⊆ PrimeSpectrum.zeroLocus (J.ideal U : Set _) := by
    intro P hP f hf
    let := chartModule U f F
    have := hFq.localized U f
    have := hFs ⟨_, U.property.basicOpen f⟩ (avoids_vanishing_locus Y U f hf)
    have vanishes : Subsingleton (LocalizedModule.Away f (F.obj U.val)) :=
      (IsLocalizedModule.iso (.powers f) (chartRes U f F)).injective.subsingleton
    exact LocalizedModule.subsingleton_iff_support_subset.mp vanishes hP (Set.mem_singleton f)
  obtain ⟨k, hk⟩ := (Rig.exists_pow_le_annihilator_iff_support_subset (J.ideal U)
    (F.obj U.val)).mpr supp
  have levelZero : level π J F k U.val = ⊥ := by
    rw [level, idealSections, J.ker_subschemeι_app U, ← Submodule.le_annihilator_iff,
      Submodule.annihilator_top]
    exact hk
  refine ⟨k, bot_unique fun x hx => ?_⟩
  exact levelZero.le (show x ∈ level π J F k U.val from hx)

theorem idealAnnihilates_idealPowQuot (k : ℕ) :
    IdealAnnihilates π I (idealPowQuot π I F k) := by
  intro U a ha z
  let E := idealPowSES π I F k
  obtain ⟨x, rfl⟩ := E.surjective U z
  rw [← E.proj.app_smul, ← LinearMap.mem_ker, ← E.exact]
  change a • x ∈ LinearMap.range (Submodule.inclusion (idealPowSub_antitone π I F k.le_succ U.val))
  rw [Submodule.range_inclusion]
  change a • x.val ∈ idealPowSub π I F (k + 1) U.val
  rw [mem_idealPowSub_iff_of_affine, pow_succ', Submodule.mul_smul]
  exact Submodule.smul_mem_smul ha ((mem_idealPowSub_iff_of_affine π I F k U x.val).mp x.property)

theorem idealPowSub_zero (U : V.Opens) : idealPowSub π I F 0 U = ⊤ := by
  apply top_unique
  intro x _
  change x ∈ level π I F 0 U
  rw [level, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
  exact Submodule.mem_top

/-- Short exact sequence at the initial step of the filtration. -/
def idealPowZeroSES : AffSES (zero π) (idealPow π I F 0) F where
  inc := AffHom.zeroFrom _
  proj :=
    { app := fun U => (idealPowSub π I F 0 U.val).subtype
      app_smul := fun _ _ _ => rfl
      naturality := fun _ => rfl }
  injective _ := Function.injective_of_subsingleton _
  surjective U := LinearMap.range_eq_top.mp
    ((Submodule.range_subtype _).trans (idealPowSub_zero π I F U.val))
  exact U := by
    change LinearMap.range (0 : (zero π).obj U.val →ₗ[R] (idealPow π I F 0).obj U.val) =
      LinearMap.ker (idealPowSub π I F 0 U.val).subtype
    rw [LinearMap.range_zero, Submodule.ker_subtype]
    rfl

end AlgebraicGeometry.OModulePresheaf
