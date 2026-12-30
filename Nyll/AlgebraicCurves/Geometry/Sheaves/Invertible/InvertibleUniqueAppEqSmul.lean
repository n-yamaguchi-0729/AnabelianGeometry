/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoMapPullbackRigSectionCompEq
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
import Nyll.SchemeTheory.Modules.Invertible.UnitAutomorphisms
import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality
import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoEvAppTensorUnit

/-! # Scalars on a line via full faithfulness of tensor product -/

@[expose] public section

universe u
open CategoryTheory MonoidalCategory
open _root_.AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsInvertible_isIso_ev_app_tensorUnit.AlgebraicGeometry.Scheme.Modules.CoevAux

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}

private theorem readScalar (a : End (𝟙_ X.Modules)) (g : M ⟶ M)
    (comm : (a.asHom ▷ M) ≫ (λ_ M).hom = (λ_ M).hom ≫ g)
    (U : X.Opens) (x : Γ(M, U)) :
    g.app U x = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (unitEndValue X a) • x := by
  have h := congrArg (fun f : 𝟙_ X.Modules ⊗ M ⟶ M =>
    f.app U (tensorSections (L := 𝟙_ X.Modules) (M := M) (1 : Γ(X, U)) x)) comm.symm
  rw [Hom.comp_app, Hom.comp_app, CategoryTheory.comp_apply, CategoryTheory.comp_apply,
    leftUnitor_hom_app_tensorSections, one_smul] at h
  have right := whiskerRight_app_tensorSections a.asHom M (U := U) (1 : Γ(X, U)) x
  erw [right] at h
  exact h.trans ((leftUnitor_hom_app_tensorSections (unitEndApp X a U 1) x).trans
    (by rw [unitEnd_app, one_mul]))

theorem IsInvertible.existsUnique_app_eq_smul (hM : IsInvertible M) (g : M ⟶ M) :
    ∃! s : Γ(X, ⊤), ∀ (U : X.Opens) (x : Γ(M, U)),
      g.app U x = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s • x := by
  have : (tensorRight M).IsEquivalence := isEquivalence_tensorRight hM
  let F := tensorRight M
  let a : End (𝟙_ X.Modules) := End.of (F.preimage ((λ_ M).hom ≫ g ≫ (λ_ M).inv))
  have comm : (a.asHom ▷ M) ≫ (λ_ M).hom = (λ_ M).hom ≫ g := by
    change F.map (F.preimage ((λ_ M).hom ≫ g ≫ (λ_ M).inv) : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) ≫
      (λ_ M).hom = _
    rw [F.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨unitEndValue X a, readScalar a g comm, ?_⟩
  intro s hs
  obtain ⟨b, rfl⟩ := unitEndValue_surjective X s
  apply congrArg (unitEndValue X)
  apply End.ext
  apply F.map_injective
  apply (cancel_mono (λ_ M).hom).mp
  change (b.asHom ▷ M) ≫ _ = (a.asHom ▷ M) ≫ _
  rw [comm]
  let k := (λ_ M).inv ≫ (b.asHom ▷ M) ≫ (λ_ M).hom
  have eq : (b.asHom ▷ M) ≫ (λ_ M).hom = (λ_ M).hom ≫ k := by
    unfold k
    rw [Iso.hom_inv_id_assoc]
  rw [eq]
  apply congrArg ((λ_ M).hom ≫ ·)
  apply hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  exact (readScalar b k eq U x).trans (hs U x).symm

end AlgebraicGeometry.Scheme.Modules
