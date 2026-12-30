/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Places.Basic

/-! # The literal residue value at a rational place with nonnegative order -/
@[expose] public section

noncomputable section
namespace AlgebraicCurve.Place

/-- At a rational place, the literal evaluation is the residue value of every
nonzero function with nonnegative order. -/
theorem hasValue_evalAt_of_ord_nonneg
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (V : Place k F) (hV : V.IsRational) (f : F) (hf : f ≠ 0)
    (hreg : 0 ≤ V.ord f) : V.HasValue f (V.evalAt f) := by
  have hmem := (V.mem_iff_ord_nonneg hf).mpr hreg
  exact ⟨hmem, (V.algebraMap_evalAt hV hmem).symm⟩

/-- No new value is selected: the finite alternative uses the original evalAt. -/
theorem ord_neg_or_hasValue_evalAt
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (V : Place k F) (hV : V.IsRational) (f : F) (hf : f ≠ 0) :
    V.ord f < 0 ∨ V.HasValue f (V.evalAt f) := by
  by_cases h : V.ord f < 0
  · exact Or.inl h
  · exact Or.inr (V.hasValue_evalAt_of_ord_nonneg hV f hf (le_of_not_gt h))

/-- At a rational place, a regular function distinct from the given constant has that value
exactly when their difference has positive order. -/
theorem mem_and_evalAt_eq_iff_ord_sub_algebraMap_pos
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) (f : F) (a : K) (hfa : f ≠ algebraMap K F a) :
    (f ∈ v.toValuationSubring ∧ v.evalAt f = a) ↔ 0 < v.ord (f - algebraMap K F a) := by
  have hvalue : (f ∈ v.toValuationSubring ∧ v.evalAt f = a) ↔ v.HasValue f a := by
    constructor
    · rintro ⟨hf, rfl⟩
      exact ⟨hf, (v.algebraMap_evalAt hv hf).symm⟩
    · intro h
      refine ⟨h.mem, ?_⟩
      rw [v.evalAt_of_mem h.mem, h.residue_eq, v.residueInv_algebraMap]
  rw [hvalue, v.hasValue_iff_vanishesAt_sub, v.vanishesAt_iff, sub_eq_zero, or_iff_right hfa]

/-- A nonzero integral function has evaluation zero at a rational place precisely when
its order is at least one. -/
theorem evalAt_eq_zero_iff_one_le_ord {K F : Type*} [Field K] [Field F]
    [Algebra K F] (x : Place K F) (hx : x.IsRational) {f : F} (hf0 : f ≠ 0)
    (hf : f ∈ x.toValuationSubring) : x.evalAt f = 0 ↔ 1 ≤ x.ord f := by
  have hfa : f ≠ algebraMap K F (0 : K) := by simpa only [map_zero] using hf0
  have h := x.mem_and_evalAt_eq_iff_ord_sub_algebraMap_pos hx f 0 hfa
  rw [map_zero, sub_zero] at h
  exact ⟨fun he => Int.add_one_le_iff.mpr (h.mp ⟨hf, he⟩),
    fun ho => (h.mpr (Int.add_one_le_iff.mp ho)).2⟩

end AlgebraicCurve.Place
