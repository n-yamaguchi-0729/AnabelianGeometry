/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions

/-! # Principal opens detect zero sections -/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.OModulePresheaf

open TopologicalSpace

/-- Finiteness of the family is unnecessary. The radical of the annihilator
contains all defining functions of the cover. -/
theorem eq_zero_of_forall_res_basicOpen_eq_zero {R : Type u} [CommRing R]
    {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} {F : OModulePresheaf π} (hF : F.IsQuasicoherent)
    (U : V.affineOpens) {ι : Type*} (h : ι → Γ(V, U.val))
    (hcov : U.val ≤ ⨆ j, V.basicOpen (h j)) (x : F.obj U.val)
    (hx : ∀ j, F.res (V.basicOpen_le (h j)) x = 0) : x = 0 := by
  let I : Ideal Γ(V, U.val) := LinearMap.ker (LinearMap.toSpanSingleton Γ(V, U.val) _ x)
  have mem (j : ι) : h j ∈ I.radical := (hF U (h j)).2 x (hx j)
  have cover : Ideal.span (I.radical : Set Γ(V, U.val)) = ⊤ := by
    rw [← U.property.self_le_iSup_basicOpen_iff]
    exact hcov.trans (iSup_le fun j => le_iSup (fun r : I.radical => V.basicOpen r.val)
      ⟨h j, mem j⟩)
  have top : I = ⊤ :=
    Ideal.radical_eq_top.mp (top_unique (cover.ge.trans (Ideal.span_le.mpr (Set.Subset.refl _))))
  have vanishes : (1 : Γ(V, U.val)) • x = 0 :=
    show (1 : Γ(V, U.val)) ∈ I from top.ge Submodule.mem_top
  exact (one_smul Γ(V, U.val) x).symm.trans vanishes

end AlgebraicGeometry.OModulePresheaf
