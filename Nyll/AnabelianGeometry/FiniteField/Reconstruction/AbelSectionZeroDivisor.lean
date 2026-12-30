/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
public import Nyll.AlgebraicCurves.Divisors.Principal.PrincipalHom
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionEvaluation

/-! # Coefficients of zero divisors of sections -/

public section

universe u

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] {D W : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

theorem effective_divOf_add_iff {f : F} (hn : f ≠ 0) :
    0 ≤ divOf f + D ↔ f ∈ LSpace D := by
  rw [mem_lSpace_iff_ord, or_iff_right hn]
  constructor
  · intro h v
    have hv := h v
    rw [zero_apply, add_apply, divOf_coeff] at hv
    omega
  · intro h v
    rw [zero_apply, add_apply, divOf_coeff]
    have hv := h v
    omega

omit [IsCurveOver K F] in
theorem effective_sub_point (hd : 0 ≤ D) (P : Place K F) {m : ℤ} (hm : m ≤ D P) :
    0 ≤ D - Finsupp.single P m := by
  intro Q
  rw [zero_apply, sub_apply]
  by_cases he : Q = P
  · subst Q
    rw [Finsupp.single_eq_same]
    exact sub_nonneg.mpr hm
  · rw [Finsupp.single_eq_of_ne he, sub_zero]
    exact hd Q

omit [IsCurveOver K F] in
theorem effective_sub_points (hd : 0 ≤ D) (P : Place K F) {n : ℕ} (hn : (n : ℤ) ≤ D P) :
    0 ≤ D - n • pt[P] := by
  rw [Finsupp.smul_single, nsmul_eq_mul, mul_one]
  exact effective_sub_point hd P hn

variable [IsAlgClosed K]

theorem coeff_le_degree_of_effective (hd : 0 ≤ D) (P : Place K F) : D P ≤ D.degree := by
  have h := degree_nonneg_of_nonneg (effective_sub_point hd P le_rfl)
  rw [map_sub, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one] at h
  exact sub_nonneg.mp h

/-- A section vanishes exactly at the points of its zero divisor. -/
theorem evalAtPoint_zero_iff_pos (P : Place K F) {α : LSpace W} (hn : α.val ≠ 0) :
    evalAtPoint W P α = 0 ↔ 0 < (divOf (K := K) α.val + W) P := by
  have hv := evalAtPoint_value P α
  have h : evalAtPoint W P α = 0 ↔ P.HasValue (P.uniformizer ^ W P * α.val) 0 :=
    ⟨fun h => h ▸ hv, hv.unique⟩
  rw [h, P.hasValue_iff_vanishesAt_sub, map_zero, sub_zero, P.vanishesAt_iff,
    or_iff_right (mul_ne_zero (zpow_ne_zero _ P.uniformizer_ne_zero) hn),
    P.ord_mul (zpow_ne_zero _ P.uniformizer_ne_zero) hn, P.ord_zpow, P.ord_uniformizer,
    mul_one, add_apply, divOf_coeff, add_comm]

theorem effective_coeff_of_eval_ne_zero {P : Place K F} {α : LSpace W}
    (he : evalAtPoint W P α ≠ 0) :
    α.val ≠ 0 ∧ (divOf (K := K) α.val + W) P = 0 := by
  have hn : α.val ≠ 0 := by
    intro h
    apply he
    rw [show α = 0 from Subtype.ext h, map_zero]
  have hm : 0 ≤ divOf α.val + W := (effective_divOf_add_iff hn).mpr α.property
  exact ⟨hn, le_antisymm (not_lt.mp (mt (evalAtPoint_zero_iff_pos P hn).mpr he)) (hm P)⟩

end AlgebraicCurve.Divisor
