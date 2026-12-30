/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.LinearDisjoint
import Nyll.SchemeTheory.RingTheory.FieldExtensions.SeparableConstantsTensor

/-! # Extending scalars when all algebraic constants come from the base -/

public section

open scoped TensorProduct

/-- The relative algebraic closure assumption implies the separable-constant
criterion for scalar extension to an arbitrary separable field. -/
theorem Algebra.TensorProduct.isField_of_isSeparable_of_forall_isAlgebraic_mem_range
    (k F K : Type*) [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K]
    [Algebra.IsSeparable k K]
    (hconst : ∀ y : F, IsAlgebraic k y → y ∈ (algebraMap k F).range) :
    IsField (F ⊗[k] K) := by
  apply Algebra.TensorProduct.isField_of_isSeparable_of_forall_isSeparable_mem_range
  intro x hx
  exact hconst x hx.isIntegral.isAlgebraic
