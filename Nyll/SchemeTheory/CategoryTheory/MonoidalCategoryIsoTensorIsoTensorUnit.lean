/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import StacksFrontier.CategoryTheory.Monoidal.InvertibleObject

/-!
# Isomorphisms detected by tensoring with an invertible object

Cancels a tensor factor equipped with a tensor inverse in a braided monoidal category.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.CategoryTheory.Proofs
namespace CategoryTheory_MonoidalCategory_nonempty_iso_of_tensor_iso_tensorUnit

universe v u

open _root_.CategoryTheory
open _root_.CategoryTheory.MonoidalCategory

theorem _root_.CategoryTheory.MonoidalCategory.nonempty_iso_of_tensor_iso_tensorUnit {C : Type
  u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {M N M' N' : C} (e : M ≅ M') (h : Nonempty (M ⊗ N ≅ 𝟙_ C)) (h' : Nonempty (M' ⊗ N' ≅ 𝟙_ C)) :
    Nonempty (N ≅ N') := by
  obtain ⟨i⟩ := h
  obtain ⟨i'⟩ := h'
  let ev' : M ⊗ N' ≅ 𝟙_ C := whiskerRightIso e N' ≪≫ i'
  let a : HasInverse M := ⟨N, i, β_ N M ≪≫ i⟩
  let b : HasInverse M := ⟨N', ev', β_ N' M ≪≫ ev'⟩
  exact ⟨a.inv_iso b⟩

end CategoryTheory_MonoidalCategory_nonempty_iso_of_tensor_iso_tensorUnit
end AlgebraicCurves.Foundations.CategoryTheory.Proofs
end ProofImplementation
