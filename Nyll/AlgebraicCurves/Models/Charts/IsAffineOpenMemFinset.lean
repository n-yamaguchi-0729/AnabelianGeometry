/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.InfiniteSetOfIsClosedSingleton
public import Nyll.AlgebraicCurves.Models.Charts.ProperOpenAffine

/-!
# Affine open neighbourhoods of finite sets on smooth proper curves
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicCurve

universe u

/-- Every finite set of points of this curve lies in an affine open subscheme. -/
theorem exists_isAffineOpen_forall_mem_of_finset
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (F : Finset C) : ∃ U : C.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U := by
  classical
  have hclosed := infinite_setOf_isClosed_singleton c
  obtain ⟨q, hq, hqF⟩ := hclosed.exists_notMem_finset F
  obtain ⟨p, -, hpq⟩ := hclosed.exists_notMem_finite (Set.finite_singleton q)
  let U : C.Opens := ⟨({q} : Set C)ᶜ, hq.isOpen_compl⟩
  let : Nonempty U := ⟨⟨p, hpq⟩⟩
  have hU : U ≠ ⊤ := by
    intro h
    have hqU : q ∈ U := h.symm ▸ Opens.mem_top q
    exact hqU rfl
  refine ⟨U, isAffineOpen_of_ne_top_of_isAlgClosed c U hU, ?_⟩
  intro x hx
  exact fun h => hqF ((Set.mem_singleton_iff.mp h) ▸ hx)

end AlgebraicCurve
