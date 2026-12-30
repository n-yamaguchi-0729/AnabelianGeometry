/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
import Nyll.AlgebraicCurves.Places.ValuationRings.FinsetNotMemToValuationSubringOrOrdSubAlgebraMapPosImpMem

/-! # Finitely many places are poles or take prescribed values -/

public section

open AlgebraicCurve

/-- Over rational places a nonconstant function has finitely many poles and takes finitely
many prescribed values at only finitely many places. -/
theorem AlgebraicCurve.Place.finite_setOf_not_mem_toValuationSubring_or_evalAt_mem
    {K F : Type*} [Field K] [Field F] [Algebra K F] [HasPrincipalDivisors K F]
    (hrat : ∀ v : Place K F, v.IsRational)
    (x : F) (hx : x ∉ Set.range (algebraMap K F)) (T : Finset K) :
    {v : Place K F | x ∉ v.toValuationSubring ∨ v.evalAt x ∈ (T : Set K)}.Finite := by
  have hnc (c : K) : x ≠ algebraMap K F c := fun h => hx ⟨c, h.symm⟩
  obtain ⟨S, hS⟩ :=
    Place.exists_finset_forall_notMem_toValuationSubring_or_ord_sub_algebraMap_pos_imp_mem
    x hnc T
  refine S.finite_toSet.subset fun v hv => hS v ?_
  by_cases hm : x ∈ v.toValuationSubring
  · have hT := hv.resolve_left (not_not_intro hm)
    have hm' : x - algebraMap K F (v.evalAt x) ∈ v.toValuationSubring :=
      sub_mem hm (v.algebraMap_mem' _)
    have hpos := (v.mem_maximalIdeal_iff_ord_pos (sub_ne_zero.mpr (hnc (v.evalAt x))) hm').mp
      (v.sub_evalAt_mem_maximalIdeal (hrat v) hm)
    exact Or.inr ⟨v.evalAt x, hT, hpos⟩
  · exact Or.inl hm
