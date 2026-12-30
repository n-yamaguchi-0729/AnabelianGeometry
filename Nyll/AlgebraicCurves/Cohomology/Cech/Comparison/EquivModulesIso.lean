/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf

/-! # Cohomology is invariant under isomorphism of coefficient sheaves -/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.OModulePresheaf

open Scheme.Modules (toOModulePresheaf toOModulePresheafHom)

theorem nonempty_cechEquiv_ofModules_of_iso
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) {M M' : V.Modules} (e : M
      ≅ M')
    (K : V.OrderedAffineCover) :
    Nonempty ((toOModulePresheaf π M).H0 K ≃ₗ[R] (toOModulePresheaf π M').H0 K) ∧
      (∀ i : ℕ, Nonempty ((toOModulePresheaf π M).HSucc K i ≃ₗ[R]
        (toOModulePresheaf π M').HSucc K i)) ∧
      ((toOModulePresheaf π M).CechFinite K ↔ (toOModulePresheaf π
        M').CechFinite K) := by
  let F := toOModulePresheaf π M
  let G := toOModulePresheaf π M'
  let f := toOModulePresheafHom π e.hom
  let g := toOModulePresheafHom π e.inv
  let app (U : V.Opens) : F.obj U ≃ₗ[R] G.obj U :=
    { f.app U with
      invFun := g.app U
      left_inv x := congrArg (fun a : M ⟶ M => a.app U x) e.hom_inv_id
      right_inv y := congrArg (fun a : M' ⟶ M' => a.app U y) e.inv_hom_id }
  let iso (q : ℕ) : F.cochain K q ≃ₗ[R] G.cochain K q :=
    LinearEquiv.piCongrRight fun s : K.Idx q => app (K.inter s)
  have compat (q : ℕ) (x : F.cochain K q) :
      iso (q + 1) (F.d K q x) = G.d K q (iso q x) := by
    funext s
    change f.app (K.inter s) (F.d K q x s) = _
    erw [d_apply, map_sum, d_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [map_zsmul, f.naturality_apply]; rfl
  exact ⟨⟨LinearEquiv.cochainKernelEquiv (F.d K) (G.d K) iso compat 0⟩,
    fun q => ⟨LinearEquiv.cochainQuotientEquiv (F.d K) (G.d K) iso compat q⟩,
    F.cechFinite_iff_of_cochain_equiv G K K iso compat⟩

end AlgebraicGeometry.OModulePresheaf
