/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionDivision

/-! # Detecting an order of vanishing by a bounded system of equations -/

public section

universe u

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
  [IsAlgClosed K] {D T : Divisor K F}

/-- The multiplier h is a unit at P in its prescribed frame. Hence the
identity gives the requested lower bound on the vanishing order. -/
theorem section_order_of_division (n : ℕ) (P : Place K F) {f : LSpace D}
    (hf : f.val ≠ 0) {x : LSpace T} (hx : x.val ≠ 0) (he : evalAtPoint T P x = 0)
    {h : LSpace (n • T + T)} (hh : evalAtPoint (n • T + T) P h = 1)
    {g : LSpace (D + T)} (heq : f.val * h.val = x.val ^ n * g.val) :
    (n : ℤ) ≤ (divOf (K := K) f.val + D) P := by
  obtain ⟨hn, hz⟩ := effective_coeff_of_eval_ne_zero (hh.trans_ne one_ne_zero)
  have hg : g.val ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at heq
    exact mul_ne_zero hf hn heq
  have hb := balanced_sections D T n hf hn hx hg heq
  have hP := DFunLike.congr_fun hb P
  rw [add_apply, hz, add_zero, add_apply (n • (divOf (K := K) x.val + T)),
    _root_.smul_apply, nsmul_eq_mul] at hP
  have hp : 1 ≤ (divOf (K := K) x.val + T) P := (evalAtPoint_zero_iff_pos P hx).mp he
  have hg' : 0 ≤ (divOf (K := K) g.val + (D + T)) P :=
    ((effective_divOf_add_iff hg).mpr g.property) P
  have hm := mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg n)
  rw [mul_one] at hm
  rw [hP]
  exact le_add_of_le_of_nonneg hm hg'

variable [Algebra.EssFiniteType K F]

/-- The right side uses only equality of functions, point evaluation, and
quantifiers over three fixed finite-dimensional spaces. -/
theorem section_order_iff (hT : 2 * (genusFF K F : ℤ) + 1 ≤ T.degree)
    (n : ℕ) (P : Place K F) {f : LSpace D} (hf : f.val ≠ 0) :
    (n : ℤ) ≤ (divOf (K := K) f.val + D) P ↔
      ∃ x : LSpace T, x.val ≠ 0 ∧ evalAtPoint T P x = 0 ∧
        ∃ h : LSpace (n • T + T), evalAtPoint (n • T + T) P h = 1 ∧
          ∃ g : LSpace (D + T), f.val * h.val = x.val ^ n * g.val := by
  refine ⟨exists_section_division hT n P hf, ?_⟩
  rintro ⟨x, hx, he, h, hh, g, hg⟩
  exact section_order_of_division n P hf hx he hh hg

end AlgebraicCurve.Divisor
