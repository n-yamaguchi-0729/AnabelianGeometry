/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayBicomplex

import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence
import Mathlib.Tactic.Choose
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Relative Čech cohomology preserves quasicoherence on separated schemes -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.OModulePresheaf

namespace Leray

section

variable {R : Type u} [CommRing R] {V Z : Scheme.{u}} (p : V ⟶ Z) (π : Z ⟶ Spec (.of R))
  (K : V.OrderedAffineCover)

private theorem chart_quasi [IsSeparated π] {W : V.Opens} (hW : IsAffineOpen W) :
    (pullOpen p π W).IsQuasicoherent := by
  intro U f
  let T := W ⊓ p ⁻¹ᵁ U.val
  let g := (p.appLE U.val T inf_le_right).hom f
  let i := inf_le_inf_left W (p.preimage_mono (Z.basicOpen_le f))
  have e : W ⊓ p ⁻¹ᵁ Z.basicOpen f = V.basicOpen g := by
    change _ = V.basicOpen ((V.presheaf.map
      (homOfLE (inf_le_right : T ≤ p ⁻¹ᵁ U.val)).op).hom ((p.app U.val).hom f))
    rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    rw [inf_assoc, inf_eq_right.mpr (p.preimage_mono (Z.basicOpen_le f))]
  have hT : IsAffineOpen T := Scheme.OrderedAffineCover.fiberAffineOpen p π hW U.property
  obtain ⟨lift, kill⟩ := on_equal_open (isQuasicoherent_unit (p ≫ π)) ⟨T, hT⟩ g e i
  constructor
  · intro x
    obtain ⟨n, y, hy⟩ := lift x
    refine ⟨n, y, hy.trans ?_⟩
    let t : Γ(V, W ⊓ p ⁻¹ᵁ Z.basicOpen f) := x
    change (V.presheaf.map (homOfLE i).op).hom (g ^ n) * t =
      (p.appLE (Z.basicOpen f) (W ⊓ p ⁻¹ᵁ Z.basicOpen f) inf_le_right).hom
        ((Z.presheaf.map (homOfLE (Z.basicOpen_le f)).op).hom (f ^ n)) * t
    dsimp only [g]
    rw [← map_pow, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply (f := Z.presheaf.map _),
      Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  · intro y hy
    obtain ⟨n, hn⟩ := kill y hy
    refine ⟨n, ?_⟩
    change (p.appLE U.val T inf_le_right).hom (f ^ n) * (show Γ(V, T) from y) = 0
    rw [map_pow]
    exact hn

private theorem columns_quasi [IsSeparated π] [IsSeparated (p ≫ π)] (q : ℕ) :
    (columns p π K q).IsQuasicoherent := by
  have each (σ : K.Idx q) := chart_quasi p π
    (Stacks.Cech.inter_isAffineOpen (p ≫ π) K.U K.isAffineOpen σ.val)
  intro U f
  constructor
  · intro x
    obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr fun σ : K.Idx q =>
      eventually_lifts (each σ) U f (x σ)).exists
    choose y hy using hn
    exact ⟨n, y, funext hy⟩
  · intro x hx
    obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr fun σ : K.Idx q =>
      eventually_killed (each σ) U f (x σ) (congrFun hx σ)).exists
    exact ⟨n, funext hn⟩

private noncomputable def toClass (q : ℕ) :
    Hom (ker (columnDifferential p π K q)) (relHPresheaf p π K q) where
  app U := (relAltHB p π K U q).mkQ
  app_smul _ _ _ := rfl
  naturality _ := rfl

private noncomputable def toCycles (q : ℕ) :
    Hom (columns p π K q) (ker (columnDifferential p π K (q + 1))) where
  app U := LinearCech.intoCycles (relAltd p π K U) ((pushOpen p π U).d_comp_d K) q
  app_smul U a x := Subtype.ext (relAltd_Γsmul p π K U q a x)
  naturality h := LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun (relRes_comm p π K h q) x).symm

/-- Compute cohomology as a quotient of the quasicoherent cycle presheaf by the
preceding differential. Degree zero uses the zero map. -/
theorem relHPresheaf_quasi [IsSeparated π] [IsSeparated (p ≫ π)] (q : ℕ) :
    (relHPresheaf p π K q).IsQuasicoherent := by
  have cycles (b : ℕ) := isQuasicoherent_ker (columnDifferential p π K b)
    (columns_quasi p π K b) (columns_quasi p π K (b + 1))
  have onto (b : ℕ) (U : Z.affineOpens) :
      Function.Surjective ((toClass p π K b).toAffHom.app U) :=
    (relAltHB p π K U.val b).mkQ_surjective
  cases q with
  | zero =>
    let z : Hom (columns p π K 0) (ker (columnDifferential p π K 0)) :=
      { app := fun _ => 0
        app_smul := fun _ _ _ => (smul_zero _).symm
        naturality := fun h => LinearMap.ext fun _ =>
          (map_zero ((ker (columnDifferential p π K 0)).res h)).symm }
    refine isQuasicoherent_of_affine_exact z.toAffHom (toClass p π K 0).toAffHom
      (onto 0) (fun U => ?_) (columns_quasi p π K 0) (cycles 0)
    change LinearMap.range (0 : relAltC p π K U.val 0 →ₗ[R] LinearMap.ker (relAltd p π K U.val 0)) =
      LinearMap.ker (relAltHB p π K U.val 0).mkQ
    rw [LinearMap.range_zero, Submodule.ker_mkQ]
    rfl
  | succ b =>
    refine isQuasicoherent_of_affine_exact (toCycles p π K b).toAffHom
      (toClass p π K (b + 1)).toAffHom (onto (b + 1)) (fun U => ?_)
      (columns_quasi p π K b) (cycles (b + 1))
    exact (LinearMap.exact_iff.mp (LinearCech.exact_out (relAltd p π K U.val)
      ((pushOpen p π U.val).d_comp_d K) b)).symm

end

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem isQuasicoherent_relHPresheaf_chow {R : Type
    u} [CommRing R]
    {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R)) [IsSeparated πZ] (D : ChowDatumProj πZ) (b : ℕ) :
    (OModulePresheaf.Leray.relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN)
      b).IsQuasicoherent := by
  exact relHPresheaf_quasi D.p πZ (ProjSpace.stdCoverPullback D.ιN) b

end Leray

end AlgebraicGeometry.OModulePresheaf
