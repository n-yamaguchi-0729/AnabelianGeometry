/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.Evaluation.HasValueIffMemEqOrOrdSubPos

/-!
# Orders of sections after removal of one point

The elementary order calculation for a removed point is shared by normalized
three-point pencils and semilocal pencils with a prescribed simple pole.
-/

@[expose] public section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A section that ceases to be a section after removing one point attains
the original divisor bound at that point. -/
theorem ord_eq_neg_of_mem_lSpace_not_mem_sub_single
    {D : Divisor K F} {f : F} (P : Place K F) (hf : f ∈ LSpace D)
    (hnot : f ∉ LSpace (D - Finsupp.single P 1)) : P.ord f = -D P := by
  classical
  have hf0 : f ≠ 0 := by
    intro h
    apply hnot
    rw [h]
    exact (LSpace (D - Finsupp.single P 1)).zero_mem
  have hbound := (mem_lSpace_iff_ord.mp hf).resolve_left hf0
  by_contra hne
  have hPbound := hbound P
  apply hnot
  apply mem_lSpace_iff_ord.mpr
  refine Or.inr (fun Q => ?_)
  rw [Finsupp.sub_apply]
  by_cases hQP : Q = P
  · subst Q
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne hQP, sub_zero]
    exact hbound Q

/-- A section vanishing at a point where the effective bound is zero remains
a section after removing that point. -/
theorem mem_lSpace_sub_single_of_hasValue_zero
    {D : Divisor K F} {f : F} (P : Place K F) (hf : f ∈ LSpace D)
    (hD : D P = 0) (hvalue : P.HasValue f 0) :
    f ∈ LSpace (D - Finsupp.single P 1) := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · exact (LSpace (D - Finsupp.single P 1)).zero_mem
  have hpos : 0 < P.ord f := by
    have h := ((P.hasValue_iff_mem_and_eq_or_ord_sub_pos f 0).mp hvalue).2
    simp only [map_zero, sub_zero] at h
    exact h.resolve_left hf0
  apply mem_lSpace_iff_ord.mpr
  refine Or.inr (fun Q => ?_)
  rw [Finsupp.sub_apply]
  by_cases hQP : Q = P
  · subst Q
    rw [hD, Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne hQP, sub_zero]
    exact (mem_lSpace_iff_ord.mp hf).resolve_left hf0 Q

end AlgebraicCurve
