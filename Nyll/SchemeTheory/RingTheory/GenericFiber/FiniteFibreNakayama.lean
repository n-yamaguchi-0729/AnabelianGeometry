/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Nakayama

/-! # Lifting generators from a fibre over a domain -/

public section

namespace Algebra.FiniteFibre

open scoped Pointwise

variable {A M I : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
  [Module.Finite A M] [Module.IsTorsionFree A M]

/-- A set of generators modulo any proper ideal has at least as many elements as
the generic rank. Multiplication by a scalar congruent to one embeds the whole
module into the span of the lifts. -/
theorem finrank_le_of_generators [Fintype I] (w : I → M) {J : Ideal A} (hj : J ≠ ⊤)
    (hw : ⊤ ≤ Submodule.span A (Set.range w) ⊔ J • (⊤ : Submodule A M)) :
    Module.finrank A M ≤ Fintype.card I := by
  let N := Submodule.span A (Set.range w)
  have hfg : (⊤ : Submodule A M).FG := Module.Finite.fg_top
  obtain ⟨a, ha, he⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    hfg le_rfl hw
  have hn : a ≠ 0 := by
    intro hz
    rw [hz, zero_sub, neg_mem_iff] at ha
    exact hj ((Ideal.eq_top_iff_one J).mpr ha)
  let f : M →ₗ[A] N := (a • LinearMap.id).codRestrict N
    (fun x => he (Submodule.smul_mem_pointwise_smul x a ⊤ Submodule.mem_top))
  have hi : Function.Injective f :=
    fun _ _ h => smul_right_injective M hn (congrArg Subtype.val h)
  have : Module.Finite A N := Module.Finite.span_of_finite A (Set.finite_range w)
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans (finrank_range_le_card w)

end Algebra.FiniteFibre
