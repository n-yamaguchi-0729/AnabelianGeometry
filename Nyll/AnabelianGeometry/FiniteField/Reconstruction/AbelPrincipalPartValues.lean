/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSimpleBounds

/-! # Simple principal parts in local coordinates -/

public section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The coefficient of a simple pole can be read as the value after
multiplication by a uniformizer. -/
theorem Place.hasValue_uniformizer_mul_iff (P : Place K F) (r : F) (a : K) :
    P.HasValue (P.uniformizer * r) a ↔
      r - algebraMap K F a / P.uniformizer ∈ P.toValuationSubring := by
  have he : P.uniformizer * r - algebraMap K F a =
      P.uniformizer * (r - algebraMap K F a / P.uniformizer) := by
    rw [mul_sub, mul_div_cancel₀ _ P.uniformizer_ne_zero]
  rw [P.hasValue_iff_vanishesAt_sub, he, P.vanishesAt_iff, P.integral_iff_order]
  generalize r - algebraMap K F a / P.uniformizer = x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mul_zero, P.ord_zero]
    exact iff_of_true (.inl rfl) le_rfl
  rw [or_iff_right (mul_ne_zero P.uniformizer_ne_zero hx),
    P.ord_mul P.uniformizer_ne_zero hx, P.ord_uniformizer]
  omega

namespace Divisor

open LSpace

variable [IsCurveOver K F] [IsAlgClosed K]

/-- Prescribing principal parts on a finite set amounts to prescribing
the evaluations in the corresponding simple-pole linear system. -/
theorem exists_principal_parts_iff_evaluation (s : Finset (Place K F))
    (u : Place K F → K) (hs : ∀ P ∉ s, u P = 0) :
    (∃ r : F, ∀ P : Place K F, r - algebraMap K F (u P) / P.uniformizer ∈ P.toValuationSubring) ↔
      ∃ f : LSpace (simpleBound s), ∀ P ∈ s, evalAtPoint (simpleBound s) P f = u P := by
  constructor
  · rintro ⟨r, hr⟩
    have hm : r ∈ LSpace (simpleBound s) := by
      by_cases hn : r = 0
      · exact mem_lSpace_iff_ord.mpr (.inl hn)
      refine mem_lSpace_iff_ord.mpr (.inr fun P => ?_)
      by_cases hp : P ∈ s
      · have h := P.ord_nonneg_of_mem ((P.hasValue_uniformizer_mul_iff _ _).mpr (hr P)).mem
        rw [P.ord_mul P.uniformizer_ne_zero hn, P.ord_uniformizer] at h
        rw [simpleBound_one hp]
        omega
      · have h := hr P
        rw [hs P hp, map_zero, zero_div, sub_zero] at h
        rw [simpleBound_zero hp, neg_zero]
        exact P.ord_nonneg_of_mem h
    refine ⟨⟨r, hm⟩, fun P hp => ?_⟩
    have h := evalAtPoint_value P (⟨r, hm⟩ : LSpace (simpleBound s))
    rw [simpleBound_one hp, zpow_one] at h
    exact h.unique ((P.hasValue_uniformizer_mul_iff _ _).mpr (hr P))
  · rintro ⟨f, hf⟩
    refine ⟨f.val, fun P => ?_⟩
    have h := evalAtPoint_value P f
    by_cases hp : P ∈ s
    · rw [simpleBound_one hp, zpow_one, hf P hp] at h
      exact (P.hasValue_uniformizer_mul_iff _ _).mp h
    · rw [simpleBound_zero hp, zpow_zero, one_mul] at h
      rw [hs P hp, map_zero, zero_div, sub_zero]
      exact h.mem

end Divisor

end AlgebraicCurve
