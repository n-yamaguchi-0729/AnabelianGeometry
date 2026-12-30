/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionFrames

/-! # Clearing the residual zeros of a section vanishing simply -/

public section

universe u

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
  {D T : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

theorem balanced_sections (D T : Divisor K F) (n : ℕ) {f h x g : F}
    (hf : f ≠ 0) (hh : h ≠ 0) (hx : x ≠ 0) (hg : g ≠ 0) (he : f * h = x ^ n * g) :
    (divOf (K := K) f + D) + (divOf (K := K) h + (n • T + T)) =
      n • (divOf (K := K) x + T) + (divOf (K := K) g + (D + T)) := by
  have hv := congrArg (divOf (K := K)) he
  rw [divOf_mul hf hh, divOf_mul (pow_ne_zero n hx) hg, divOf_pow, natCast_zsmul] at hv
  calc
    _ = (divOf (K := K) f + divOf h) + (D + (n • T + T)) := by abel
    _ = _ := by rw [hv, nsmul_add]; abel

variable [IsAlgClosed K] [Algebra.EssFiniteType K F]

/-- The section vanishes along the other zeros of x, including their multiplicities,
and its value in the fiber at P is one. -/
theorem exists_clearing_section (hT : 2 * (genusFF K F : ℤ) + 1 ≤ T.degree)
    (n : ℕ) (P : Place K F) {x : LSpace T} (hx : x.val ≠ 0)
    (he : (divOf (K := K) x.val + T) P = 1) :
    ∃ h : LSpace (n • T + T), evalAtPoint (n • T + T) P h = 1 ∧
      h.val ∈ LSpace (n • T + T - n • (divOf (K := K) x.val + T - pt[P])) := by
  let E := divOf x.val + T - pt[P]
  let H := n • T + T
  have hE : 0 ≤ E := effective_sub_point ((effective_divOf_add_iff hx).mpr x.property) P he.ge
  have hEP : E P = 0 := by
    unfold E
    rw [sub_apply, he, Finsupp.single_eq_same, sub_self]
  have heq : degree (H - n • E) = degree T + n := by
    unfold H E
    rw [map_sub, map_add, map_nsmul, map_nsmul, map_sub, map_add, degree_divOf, degree_single,
      IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, nsmul_eq_mul, nsmul_eq_mul]
    ring
  obtain ⟨h, hh⟩ := exists_unit_section (D := H - n • E) (by omega) P
  have hm : h.val ∈ LSpace H := lSpace_mono (sub_le_self _ (nsmul_nonneg hE n)) h.property
  have hp : H P = (H - n • E) P := by
    rw [sub_apply, _root_.smul_apply, hEP, smul_zero, sub_zero]
  refine ⟨⟨h.val, hm⟩, ?_, h.property⟩
  exact (evalAtPoint_eq_of_coeff hp hm h.property rfl).trans hh

/-- Dividing by a power of a local equation at P can be achieved in a fixed
finite-dimensional space, after clearing the other zeros. -/
theorem exists_section_division (hT : 2 * (genusFF K F : ℤ) + 1 ≤ T.degree)
    (n : ℕ) (P : Place K F) {f : LSpace D} (hf : f.val ≠ 0)
    (ho : (n : ℤ) ≤ (divOf (K := K) f.val + D) P) :
    ∃ x : LSpace T, x.val ≠ 0 ∧ evalAtPoint T P x = 0 ∧
      ∃ h : LSpace (n • T + T), evalAtPoint (n • T + T) P h = 1 ∧
        ∃ g : LSpace (D + T), f.val * h.val = x.val ^ n * g.val := by
  obtain ⟨x, hx, he⟩ := exists_simple_zero_section hT P
  obtain ⟨h, hh, hm⟩ := exists_clearing_section hT n P hx he
  have hn := (effective_coeff_of_eval_ne_zero (hh.trans_ne one_ne_zero)).1
  let g := f.val * h.val / x.val ^ n
  have hg : g ≠ 0 := div_ne_zero (mul_ne_zero hf hn) (pow_ne_zero n hx)
  have heq : f.val * h.val = x.val ^ n * g := by
    unfold g
    rw [mul_div_cancel₀ _ (pow_ne_zero n hx)]
  have hb := balanced_sections D T n hf hn hx hg heq
  have hf' := effective_sub_points ((effective_divOf_add_iff hf).mpr f.property) P ho
  have hh' := (effective_divOf_add_iff hn).mpr hm
  have hu : g ∈ LSpace (D + T) := by
    apply (effective_divOf_add_iff hg).mp
    calc
      _ ≤ (divOf (K := K) f.val + D - n • pt[P]) +
          (divOf (K := K) h.val + (n • T + T - n • (divOf (K := K) x.val + T - pt[P]))) :=
        add_nonneg hf' hh'
      _ = (divOf (K := K) f.val + D) + (divOf (K := K) h.val + (n • T + T)) -
          n • (divOf (K := K) x.val + T) := by
        rw [nsmul_sub]
        abel
      _ = _ := by rw [hb, add_sub_cancel_left]
  exact ⟨x, hx, (evalAtPoint_zero_iff_pos P hx).mpr (by rw [he]; exact zero_lt_one),
    h, hh, ⟨g, hu⟩, heq⟩

end AlgebraicCurve.Divisor
