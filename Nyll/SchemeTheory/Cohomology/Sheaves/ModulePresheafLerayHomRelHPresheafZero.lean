/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayDoubleComplex
import StacksFrontier.AlgebraicGeometry.CartierComplementDense.Basic

/-! # Relative degree zero from the augmented alternating Čech complex -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

open Stacks.AlgebraicGeometry.CartierComplementDense (res_trans)

namespace AlgebraicGeometry.OModulePresheaf

namespace Leray

noncomputable section

variable {R : Type u} [CommRing R] {V Z : Scheme.{u}} (p : V ⟶ Z) (π : Z ⟶ Spec (.of R))
  (K : V.OrderedAffineCover)

/-- Apply Stacks degree-zero exactness to the cover intersected with the inverse image.
This does not require that the inverse image or the base open be affine. -/
theorem relAug_exact (U : Z.Opens) :
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ π)
    Function.Injective (relAug p π K U) ∧
      LinearMap.range (relAug p π K U) = LinearMap.ker (relAltd p π K U 0) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ π)
  let W := (⊤ : V.Opens) ⊓ p ⁻¹ᵁ U
  let T := fun i => K.U i ⊓ p ⁻¹ᵁ U
  have inside (i) : T i ≤ W := inf_le_inf_right _ le_top
  have covers : W ≤ ⨆ i, T i := by
    dsimp only [T, W]
    rw [← iSup_inf_eq, K.iSup_eq_top]
  let F : V.Modules := SheafOfModules.unit V.ringCatSheaf
  let chart (b : ℕ) (σ : K.Idx b) := ⨅ j, T (σ.val j)
  have same (b : ℕ) (σ : K.Idx b) : K.inter σ ⊓ p ⁻¹ᵁ U = chart b σ := by
    change (⨅ j, K.U (σ.val j)) ⊓ p ⁻¹ᵁ U = ⨅ j, K.U (σ.val j) ⊓ p ⁻¹ᵁ U
    rw [inf_comm, inf_iInf]
    exact iInf_congr fun _ => inf_comm _ _
  let e (b : ℕ) :
      let := Stacks.Cech.cochainModule (p ≫ π) T F b
      Stacks.Cech.alternatingSubmodule (p ≫ π) T F b ≃ₗ[R] relAltC p π K U b :=
    let := Stacks.Cech.cochainModule (p ≫ π) T F b
    let := Stacks.Cech.ordCochainModule (p ≫ π) T F b
    let := fun W => Stacks.Cech.sectionsModule (p ≫ π) F W
    let adds : ∀ σ : K.Idx b, AddCommMonoid ((pushOpen p π U).obj (K.inter σ)) :=
      fun σ => ((pushOpen p π U).addCommGroup (K.inter σ)).toAddCommMonoid
    let mods := fun σ : K.Idx b => (pushOpen p π U).module (K.inter σ)
    (Stacks.Cech.ordLinearEquiv (p ≫ π) T F b).trans
      (@LinearEquiv.piCongrRight _ _ _ _ _ _ _ adds mods fun σ : K.Idx b =>
        Scheme.OrderedAffineCoverOf.resEquivOfEq (p ≫ π) (same b σ))
  let := Stacks.Cech.cochainModule (p ≫ π) T F 0
  let := Stacks.Cech.cochainModule (p ≫ π) T F 1
  let := Stacks.Cech.sectionsModule (p ≫ π) F W
  let r := Stacks.Cech.sectionsToAlternatingₗ (p ≫ π) T F inside
  let δ := Stacks.Cech.alternatingCechModuleD (p ≫ π) T F 0
  have aug (x : Γ(V, W)) : e 0 (r x) = relAug p π K U x := by
    funext σ
    exact res_trans
      ((iInf_le (fun i => T (σ.val i)) 0).trans (inside (σ.val 0)))
      (same 0 σ).le x
  have comm (z : Stacks.Cech.alternatingSubmodule (p ≫ π) T F 0) :
      e 1 (δ z) = relAltd p π K U 0 (e 0 z) := by
    funext σ
    let face (j : Fin 2) : chart 1 σ ≤ chart 0 (K.face σ j) :=
      le_iInf fun k => iInf_le (fun i => T (σ.val i)) (j.succAbove k)
    let a (j : Fin 2) : Γ(V, chart 0 (K.face σ j)) := z.val (K.face σ j).val
    change (V.presheaf.map (homOfLE (same 1 σ).le).op).hom
      (∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) •
        (V.presheaf.map (homOfLE (face j)).op).hom (a j)) = _
    rw [map_sum, relAltd_apply']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    apply congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·)
    exact (res_trans (face j) (same 1 σ).le (a j)).trans
      (res_trans (same 0 (K.face σ j)).le
        (inf_le_inf_right _ (CechCochains.inter_le_omit K.U σ.val j)) (a j)).symm
  have exactness : LinearMap.range r = LinearMap.ker δ :=
    Stacks.Cech.range_sectionsToAlternatingₗ (p ≫ π) T F inside covers
  refine ⟨fun x y h => Stacks.Cech.sectionsToAlternatingₗ_injective (p ≫ π) T F inside covers
    ((e 0).injective ((aug x).trans (h.trans (aug y).symm))), ?_⟩
  ext x
  obtain ⟨z, rfl⟩ := (e 0).surjective x
  rw [LinearMap.mem_ker, ← comm, map_eq_zero_iff _ (e 1).injective]
  change _ ↔ δ z = 0
  rw [← LinearMap.mem_ker, ← exactness]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, (e 0).injective ((aug w).trans hw)⟩,
    fun ⟨w, hw⟩ => ⟨w, (aug w).symm.trans (congrArg (e 0) hw)⟩⟩

/-- Canonical identification by restricting a section, then passing to its class. -/
def sectionClass (U : Z.Opens) :
    (pullOpen p π ⊤).obj U ≃ₗ[R] (relHPresheaf p π K 0).obj U :=
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ π)
  let h := relAug_exact p π K U
  (LinearEquiv.ofInjective (relAug p π K U) h.1).trans
    ((LinearEquiv.ofEq _ _ h.2).trans (Submodule.quotEquivOfEqBot (relAltHB p π K U 0) rfl).symm)

/-- The section-class isomorphism in the forward direction. -/
def sectionClassHom : Hom (pullOpen p π ⊤) (relHPresheaf p π K 0) where
  app U := (sectionClass p π K U).toLinearMap
  app_smul U a x := by
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ π)
    refine congrArg (relAltHB p π K U 0).mkQ (Subtype.ext (funext fun σ => ?_))
    let f := (V.presheaf.map (homOfLE (inf_le_inf_right (p ⁻¹ᵁ U)
      (le_top : K.inter σ ≤ ⊤))).op).hom
    change f ((p.appLE U (⊤ ⊓ p ⁻¹ᵁ U) inf_le_right).hom a * (show Γ(V, ⊤ ⊓ p ⁻¹ᵁ U) from x)) =
      (p.appLE U (K.inter σ ⊓ p ⁻¹ᵁ U) inf_le_right).hom a * f x
    dsimp only [f]
    erw [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  naturality {U U'} h := by
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ π)
    refine LinearMap.ext fun x =>
      congrArg (relAltHB p π K U 0).mkQ (Subtype.ext (funext fun σ => ?_))
    let F := unit (p ≫ π)
    let r := (Opens.map p.base).monotone h
    exact (F.res_res (inf_le_inf_right _ (le_top : K.inter σ ≤ ⊤))
      (inf_le_inf_left ⊤ r) x).trans
        (F.res_res (inf_le_inf_left (K.inter σ) r) (inf_le_inf_right _ le_top) x).symm

end

theorem exists_hom_relHPresheaf_zero
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    (K' : V'.OrderedAffineCover) :
    ∃ φ : OModulePresheaf.Hom (OModulePresheaf.Leray.relHPresheaf p πZ K' 0)
        (OModulePresheaf.Leray.pullOpen p πZ (⊤ : V'.Opens)),
      (∀ U : Z.Opens, Function.Bijective (φ.app U)) ∧
      ∀ (U : Z.Opens) (x : LinearMap.ker (OModulePresheaf.Leray.relAltd p πZ K' U 0)),
        OModulePresheaf.Leray.relAug p πZ K' U (φ.app U (Submodule.Quotient.mk x)) = x.val := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  let e := sectionClass p πZ K'
  let f := sectionClassHom p πZ K'
  let g : Hom (relHPresheaf p πZ K' 0) (pullOpen p πZ ⊤) :=
    { app := fun U => (e U).symm.toLinearMap
      app_smul := fun U a z => (e U).injective <| by
        change e U ((e U).symm (a • z)) = e U (a • (e U).symm z)
        rw [(e U).apply_symm_apply]
        exact ((f.app_smul U a ((e U).symm z)).trans
          (congrArg (a • ·) ((e U).apply_symm_apply z))).symm
      naturality := fun {U U'} h => LinearMap.ext fun z => (e U).injective <| by
        let G := relHPresheaf p πZ K' 0
        change e U ((e U).symm (G.res h z)) = _
        rw [(e U).apply_symm_apply]
        exact ((f.naturality_apply h ((e U').symm z)).trans
          (congrArg (G.res h) ((e U').apply_symm_apply z))).symm }
  refine ⟨g, fun U => (e U).symm.bijective, fun U x => ?_⟩
  let q := Submodule.quotEquivOfEqBot (relAltHB p πZ K' U 0) rfl
  exact congrArg (fun z => (q z).val) ((e U).apply_symm_apply (Submodule.Quotient.mk x))

end Leray

end AlgebraicGeometry.OModulePresheaf
