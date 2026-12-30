/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusSections

/-! # Vanishing coefficients of a boundary evaluation equation -/

public section

universe u

namespace AlgebraicCurve.Divisor

open LSpace ThetaCycle

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] {r : ℕ} {P : Fin r → Place K F} {D : Divisor K F}
  {l : (Fin r → K) →ₗ[K] K}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

private theorem mem_except_one_of_evaluation (hi : Function.Injective P) (i : Fin r)
    {f : LSpace D} (hf : ∀ j, evalAtPoint D (P j) f = (Pi.single i (1 : K) : Fin r → K) j) :
    0 < ell (D - tupleDivisor P + pt[P i]) := by
  have h₁ := hf i
  rw [Pi.single_eq_same] at h₁
  have hn := (effective_coeff_of_eval_ne_zero (h₁.trans_ne one_ne_zero)).1
  apply (ell_pos_iff_completeLinearSystem_nonempty (P i) _).mpr
  refine ⟨divOf f.val + (D - tupleDivisor P + pt[P i]), ?_, ?_⟩
  · rw [← add_assoc, ← add_sub_assoc]
    intro v
    have hv : 0 ≤ (divOf (K := K) f.val + D) v := (effective_divOf_add_iff hn).mpr f.property v
    rw [zero_apply, add_apply, sub_apply]
    by_cases hp : v ∈ Set.range P
    · obtain ⟨j, rfl⟩ := hp
      rw [tupleDivisor_apply_of_injective hi]
      rcases eq_or_ne j i with rfl | hj
      · rw [Finsupp.single_eq_same, sub_add_cancel]
        exact hv
      rw [Finsupp.single_eq_of_ne (hi.ne hj), add_zero]
      have ht := (evalAtPoint_zero_iff_pos (P j) hn).mp
        ((hf j).trans (Pi.single_eq_of_ne hj _))
      omega
    · rw [tupleDivisor_apply_of_notMem hp, Finsupp.single_eq_of_ne
        (show v ≠ P i from fun he => hp ⟨i, he.symm⟩), sub_zero, add_zero]
      exact hv
  · rw [add_sub_cancel_right]
    exact mem_principal.mp (divOf_mem_principal hn)

/-- The missing coefficients correspond exactly to effective classes
after imposing all point conditions but one. -/
theorem BoundaryForm.coeff_eq_zero_iff (hl : BoundaryForm P D l)
    (hi : Function.Injective P) (hz : ell (D - tupleDivisor P) = 0) (i : Fin r) :
    l (Pi.single i 1) = 0 ↔ 0 < ell (D - tupleDivisor P + pt[P i]) := by
  rw [hl]
  refine ⟨fun ⟨_, hf⟩ => mem_except_one_of_evaluation hi i hf, fun h => ?_⟩
  let C := D - tupleDivisor P + pt[P i]
  obtain ⟨f, hf⟩ := exists_evalAtPoint_one_of_drop C (P i) (by
    rw [show C - pt[P i] = D - tupleDivisor P from add_sub_cancel_right _ _, hz]
    exact h)
  have hle : C ≤ D := by
    exact (add_le_add le_rfl (point_le_tupleDivisor P i)).trans_eq (sub_add_cancel _ _)
  let g : LSpace D := ⟨f.val, lSpace_mono hle f.property⟩
  refine ⟨g, fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same]
    exact (evalAtPoint_eq_of_coeff (D := D) (E := C) (v := P i)
      (by unfold C
          rw [add_apply, sub_apply,
            tupleDivisor_apply_of_injective hi, Finsupp.single_eq_same, sub_add_cancel])
      g.property f.property rfl).trans hf
  rw [Pi.single_eq_of_ne hj]
  have hn := (effective_coeff_of_eval_ne_zero (hf.trans_ne one_ne_zero)).1
  apply (evalAtPoint_zero_iff_pos (P j) (α := g) hn).mpr
  have hv : 0 ≤ (divOf (K := K) f.val + (D - tupleDivisor P + pt[P i])) (P j) :=
    (effective_divOf_add_iff hn).mpr f.property (P j)
  rw [← add_assoc, ← add_sub_assoc, add_apply, sub_apply,
    tupleDivisor_apply_of_injective hi, Finsupp.single_eq_of_ne (hi.ne hj), add_zero] at hv
  exact lt_of_lt_of_le zero_lt_one (sub_nonneg.mp hv)

end AlgebraicCurve.Divisor
