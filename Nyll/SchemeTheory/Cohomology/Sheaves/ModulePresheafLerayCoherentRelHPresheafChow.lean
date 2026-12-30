/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.Noetherian
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayDoubleComplex
public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteUnitClosedImmersionProj
public import Nyll.SchemeTheory.ProjectiveSpace.BaseChange
public import Nyll.SchemeTheory.ProjectiveSpace.StandardChartsBaseChange
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayBicomplex

import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange
import StacksFrontier.AlgebraicGeometry.Segre.Basic
import Nyll.SchemeTheory.HomologicalAlgebra.LinearCochainEquiv
import StacksFrontier.AlgebraicGeometry.CartierComplementDense.Basic

/-! # Relative finiteness for a projective Chow modification -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

open Stacks.AlgebraicGeometry.CartierComplementDense (res_trans)

namespace AlgebraicGeometry.OModulePresheaf.Leray

variable {R : Type u} [CommRing R] {X Z : Scheme.{u}} (p : X ⟶ Z) (π : Z ⟶ Spec (.of R))
  {W : Z.Opens} (hW : IsAffineOpen W)

theorem restrict_scalars (O : (p ⁻¹ᵁ W).toScheme.Opens) :
    ((p ∣_ W) ≫ hW.isoSpec.hom).sectionsRingMap O =
      p.appLE W ((p ⁻¹ᵁ W).ι ''ᵁ O) (Scheme.Opens.ι_image_le _ _) := by
  have base : hW.isoSpec.hom.sectionsRingMap ⊤ = W.topIso.inv := by
    rw [Scheme.Hom.sectionsRingMap]
    have eq : hW.isoSpec.hom.appLE ⊤ ⊤ le_top = hW.isoSpec.hom.appTop := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    rw [eq]
    rw [IsAffineOpen.isoSpec_hom_appTop]
    exact (Scheme.ΓSpecIso Γ(Z, W)).inv_hom_id_assoc _
  rw [← Scheme.Hom.sectionsRingMap_comp (p ∣_ W) hW.isoSpec.hom
    (show O ≤ (p ∣_ W) ⁻¹ᵁ ⊤ from le_top), base, morphismRestrict_appLE, Scheme.Opens.topIso_inv]
  erw [Scheme.Hom.map_appLE]

/-- Compare one factor of the relative column to the corresponding chart over Spec Γ(W). -/
private def factor (f : (p ⁻¹ᵁ W).toScheme ⟶ Spec (.of Γ(Z, W)))
    (hf : f = (p ∣_ W) ≫ hW.isoSpec.hom) (U : X.Opens) (O : (p ⁻¹ᵁ W).toScheme.Opens)
    (e : (p ⁻¹ᵁ W).ι ''ᵁ O = U ⊓ p ⁻¹ᵁ W) :
    (unit f).obj O ≃ₗ[Γ(Z, W)] (pullOpen p π U).obj W := by
  let r := (X.presheaf.map (homOfLE e.ge).op).hom
  let m : (unit f).obj O →ₗ[Γ(Z, W)] (pullOpen p π U).obj W :=
    { toFun := r
      map_add' := map_add r
      map_smul' := fun a x => by
        change r ((f.sectionsRingMap O).hom a * (show Γ((p ⁻¹ᵁ W).toScheme, O) from x)) =
          (p.appLE W (U ⊓ p ⁻¹ᵁ W) inf_le_right).hom a * r x
        erw [map_mul, hf, restrict_scalars]
        dsimp only [r]
        erw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map] }
  exact LinearEquiv.ofBijective m
    (Scheme.OrderedAffineCoverOf.resEquivOfEq (p ≫ π) e.symm).bijective

private theorem finite_quotient_sections {M N T : OModulePresheaf π}
    (f : Hom M N) (g : Hom N T) (U : Z.Opens)
    (h : ∀ (a : Γ(Z, U)) (x : (ker g).obj U),
      x ∈ (LinearMap.range (f.app U)).comap (LinearMap.ker (g.app U)).subtype →
      a • x ∈ (LinearMap.range (f.app U)).comap (LinearMap.ker (g.app U)).subtype)
    (fin : Module.Finite Γ(Z, U) (↥(LinearMap.ker (g.appSections U)) ⧸
      (LinearMap.range (f.appSections U)).comap (LinearMap.ker (g.appSections U)).subtype)) :
    let B := (LinearMap.range (f.app U)).comap (LinearMap.ker (g.app U)).subtype
    @Module.Finite Γ(Z, U) (↥(LinearMap.ker (g.app U)) ⧸ B) _ _
      (quotientModuleSections U (M := ker g) B h) := by
  exact fin

/-- Work over the section ring so the comparison transports finite generation. -/
private theorem finite_columns (K : X.OrderedAffineCover)
    {Y : Scheme.{u}} {f : Y ⟶ Spec (.of Γ(Z, W))} (L : Y.OrderedAffineCover)
    (fin : (unit f).CechFinite L)
    (e : ∀ i, (unit f).cochain L i ≃ₗ[Γ(Z, W)] relAltC p π K W i)
    (he : ∀ i x, e (i + 1) ((unit f).d L i x) = relAltd p π K W i (e i x)) (b : ℕ) :
    Module.Finite Γ(Z, W) ((relHPresheaf p π K b).obj W) := by
  let d (i : ℕ) : relAltC p π K W i →ₗ[Γ(Z, W)] relAltC p π K W (i + 1) :=
    (columnDifferential p π K i).appSections W
  let cycles := LinearEquiv.cochainKernelEquiv ((unit f).d L) d e he
  cases b with
  | zero =>
    have := fin.1
    let B : Submodule Γ(Z, W) (LinearMap.ker (d 0)) := ⊥
    change Module.Finite Γ(Z, W) (↥(LinearMap.ker (d 0)) ⧸ B)
    exact Module.Finite.equiv ((cycles 0).trans (Submodule.quotEquivOfEqBot B rfl).symm)
  | succ i =>
    have := fin.2 i
    have finite : Module.Finite Γ(Z, W) (LinearCech.Next d i) :=
      Module.Finite.equiv (Submodule.Quotient.equiv _ _ (cycles (i + 1))
        (LinearEquiv.cochain_map_boundaries ((unit f).d L) d e he i))
    exact finite_quotient_sections π (columnDifferential p π K i)
      (columnDifferential p π K (i + 1)) W (relAltHB_Γsmul p π K W (i + 1)) finite

attribute [local instance] MvPolynomial.gradedAlgebra

variable (D : ChowDatumProj π)

private theorem finite_restriction [IsNoetherianRing Γ(Z, W)]
    (j : (D.p ⁻¹ᵁ W).toScheme ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (D.Nd + 1)) Γ(Z, W))) [IsClosedImmersion j]
    (base : j ≫ ProjSpace.π Γ(Z, W) D.Nd = (D.p ∣_ W) ≫ hW.isoSpec.hom)
    (charts : ∀ a, (ProjSpace.stdCoverPullback j).U a =
      (D.p ⁻¹ᵁ W).ι ⁻¹ᵁ (ProjSpace.stdCoverPullback D.ιN).U a) (b : ℕ) :
    Module.Finite Γ(Z, W)
      ((relHPresheaf D.p π (ProjSpace.stdCoverPullback D.ιN) b).obj W) := by
  let K := ProjSpace.stdCoverPullback D.ιN
  let L := ProjSpace.stdCoverPullback j
  let f := j ≫ ProjSpace.π Γ(Z, W) D.Nd
  have eq {i : ℕ} (s : L.Idx i) : (D.p ⁻¹ᵁ W).ι ''ᵁ L.inter s = K.inter s ⊓ D.p ⁻¹ᵁ W := by
    have pull : L.inter s = (D.p ⁻¹ᵁ W).ι ⁻¹ᵁ K.inter s :=
      (iInf_congr fun k => charts (s.val k)).trans (Stacks.Cech.preimage_iInf _ _).symm
    rw [pull, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
  let e (i : ℕ) : (unit f).cochain L i ≃ₗ[Γ(Z, W)] relAltC D.p π K W i :=
    let adds := fun s : L.Idx i => ((pushOpen D.p π W).addCommGroup (K.inter s)).toAddCommMonoid
    let mods : ∀ s : L.Idx i, Module Γ(Z, W) ((pushOpen D.p π W).obj (K.inter s)) :=
      fun s => (pullOpen D.p π (K.inter s)).moduleSections W
    @LinearEquiv.piCongrRight _ _ _ _ _ _ _ adds mods fun s : L.Idx i =>
      factor D.p π hW f base (K.inter s) (L.inter s) (eq s)
  refine finite_columns D.p π K (f := f) L (cechFinite_unit_of_isClosedImmersion_proj j) e ?_ b
  intro i x
  funext s
  change (D.V'.presheaf.map (homOfLE (eq s).ge).op).hom ((unit f).d L i x s) = _
  erw [d_apply, map_sum, relAltd_apply']
  refine Finset.sum_congr rfl fun k _ => ?_
  erw [map_zsmul]
  refine congrArg (((-1 : ℤ) ^ k.val) • ·) ?_
  have res := (D.p ⁻¹ᵁ W).ι.image_mono (CechCochains.inter_le_omit L.U s.val k)
  exact (res_trans res (eq s).ge (x (L.face s k))).trans
    (res_trans (eq (L.face s k)).ge
      (inf_le_inf_right _ (CechCochains.inter_le_omit K.U s.val k)) (x (L.face s k))).symm

theorem isCoherent_relHPresheaf_chow [IsNoetherianRing R] [IsProper π] (b : ℕ) :
    (relHPresheaf D.p π (ProjSpace.stdCoverPullback D.ιN) b).IsCoherent := by
  intro U
  let W := U.val
  let Y := D.p ⁻¹ᵁ W
  let := Scheme.TwoAffineOpenCover.algebraOfHom π W
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherianRing Γ(Z, W) := IsLocallyNoetherian.component_noetherian U
  let f := (D.p ∣_ W) ≫ U.property.isoSpec.hom
  let sq := ProjSpace.isPullback_map R Γ(Z, W) D.Nd
  have comm : (Y.ι ≫ D.ιN) ≫ ProjSpace.π R D.Nd =
      f ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(Z, W))) := by
    rw [Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp π U.property,
      Category.assoc, D.hoverN, ← Category.assoc, ← morphismRestrict_ι]
    unfold f
    simp only [Category.assoc]
    exact congrArg (fun a => (D.p ∣_ W) ≫ a)
      (U.property.isoSpec_hom_fromSpec_assoc π).symm
  let j := sq.lift _ _ comm
  have hj : j ≫ ProjSpace.π Γ(Z, W) D.Nd = f := sq.lift_snd _ _ comm
  have hj' : j ≫ ProjSpace.map R Γ(Z, W) D.Nd = Y.ι ≫ D.ιN := sq.lift_fst _ _ comm
  have : Mono j := mono_of_mono_fac hj'
  have : IsClosedImmersion j := isClosedImmersion_of_mono_of_isProper_of_comp f
    (ProjSpace.π Γ(Z, W) D.Nd) j hj
  refine finite_restriction π U.property D j hj ?_ b
  intro a
  change j ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X a.down) =
    Y.ι ⁻¹ᵁ D.ιN ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X a.down)
  rw [← ProjSpace.map_preimage_basicOpen_X R Γ(Z, W) D.Nd a.down,
    ← Scheme.Hom.comp_preimage, hj', Scheme.Hom.comp_preimage]

end AlgebraicGeometry.OModulePresheaf.Leray
