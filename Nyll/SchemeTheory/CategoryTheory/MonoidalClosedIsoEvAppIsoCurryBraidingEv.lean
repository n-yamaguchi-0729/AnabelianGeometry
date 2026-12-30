/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import StacksFrontier.AlgebraicGeometry.TensorPowers.Monoidal

/-! # Evaluation and reflexivity via tensor equivalences -/

@[expose] public section

universe v u

namespace CategoryTheory.MonoidalClosed

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

theorem evaluation_of_equivalence (M : C) [(tensorLeft M).IsEquivalence] (X : C) :
    IsIso ((ihom.ev M).app X) := by
  let adj := (tensorLeft M).asEquivalence.toAdjunction
  let cmp := (ihom.adjunction M).rightAdjointUniq adj
  have eq : (tensorLeft M).map (cmp.hom.app X) ≫ adj.counit.app X = (ihom.ev M).app X :=
    Adjunction.rightAdjointUniq_hom_app_counit (ihom.adjunction M) adj X
  rw [← eq]
  change IsIso ((tensorLeft M).map (cmp.hom.app X) ≫
    (tensorLeft M).asEquivalence.counitIso.hom.app X)
  infer_instance

theorem curry_isIso_of_tensor_equivalence {A B D : C} [(tensorLeft A).IsEquivalence]
    (f : A ⊗ B ⟶ D) [IsIso f] : IsIso (curry f) := by
  have : IsIso ((ihom.ev A).app D) := evaluation_of_equivalence A D
  suffices h : IsIso ((tensorLeft A).map (curry f)) from
    isIso_of_reflects_iso _ (tensorLeft A)
  apply (isIso_comp_right_iff _ ((ihom.ev A).app D)).mp
  change IsIso ((A ◁ curry f) ≫ (ihom.ev A).app D)
  rw [← uncurry_eq, uncurry_curry]
  infer_instance

theorem isIso_ev_app_and_isIso_curry_braiding_ev_of_tensor_iso_unit
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]
    {M N : C} (e : M ⊗ N ≅ 𝟙_ C) :
    (∀ X : C, IsIso ((ihom.ev M).app X)) ∧
      IsIso (MonoidalClosed.curry
        ((β_ ((ihom M).obj (𝟙_ C)) M).hom ≫ (ihom.ev M).app (𝟙_ C))) := by
  let inv : Stacks.TensorPowers.TensorInverse M := ⟨N, e, β_ N M ≪≫ e⟩
  have : (tensorLeft M).IsEquivalence := inv.isEquivalence_tensorLeft
  refine ⟨evaluation_of_equivalence M, ?_⟩
  let D := (ihom M).obj (𝟙_ C)
  have : IsIso ((ihom.ev M).app (𝟙_ C)) := evaluation_of_equivalence M _
  let pair : M ⊗ D ≅ 𝟙_ C := asIso ((ihom.ev M).app (𝟙_ C))
  let dualInv : Stacks.TensorPowers.TensorInverse D := ⟨M, β_ D M ≪≫ pair, pair⟩
  have : (tensorLeft D).IsEquivalence := dualInv.isEquivalence_tensorLeft
  exact curry_isIso_of_tensor_equivalence ((β_ D M).hom ≫ (ihom.ev M).app (𝟙_ C))

end CategoryTheory.MonoidalClosed
