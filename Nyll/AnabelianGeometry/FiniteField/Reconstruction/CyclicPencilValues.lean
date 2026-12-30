/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilCyclic
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilOppositeValues
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilSectionRatio

/-! # Evaluating the cyclic relation in a pencil -/

public section

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [IsCurveOver K F]
  {P Q R : Place K F} {x : F}

omit [IsAlgClosed K] in
private theorem sub_divisors_eq_ord_ratio {D H T W : Divisor K F} {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : D + T = divOf a + W) (hh : H + T = divOf b + W)
    (v : Place K F) : (D - H) v = v.ord (a / b) := by
  rw [← add_sub_add_right_eq_sub D H T, hd, hh, add_sub_add_right_eq_sub,
    sub_apply, divOf_coeff, divOf_coeff, div_eq_mul_inv,
    v.ord_mul ha (inv_ne_zero hb), v.ord_inv, sub_eq_add_neg]

/-- Evaluating a pencil at zero, infinity and a third finite value gives
a cyclic equation without any restriction on the characteristic. -/
theorem cyclicAt_pencil_iff (D : Divisor K F) (hp : P.HasValue x 0)
    (hq : Q.ord x < 0) {m : K} (hr : R.HasValue x m)
    (a b c : K) (hc : c ≠ 0) (hmc : m ≠ c) :
    CyclicAt (divOf (x - algebraMap K F a) + D) (divOf (x - algebraMap K F b) + D)
      (divOf (x - algebraMap K F c) + D) P Q R ↔ a * (m - c) = c * (m - b) := by
  have ha' := sub_scalar_ne_zero_at_pole hq a
  have hb' := sub_scalar_ne_zero_at_pole hq b
  have hc' := sub_scalar_ne_zero_at_pole hq c
  have h₁ := quotient_value (hp.sub (P.hasValue_algebraMap a))
    (hp.sub (P.hasValue_algebraMap c)) (sub_ne_zero.mpr hc.symm)
  rw [zero_sub, zero_sub, neg_div_neg_eq] at h₁
  have h₂ := quotient_value (hr.sub (R.hasValue_algebraMap b))
    (hr.sub (R.hasValue_algebraMap c)) (sub_ne_zero.mpr hmc)
  rw [cyclicAt_iff_of_values (div_ne_zero ha' hc') (div_ne_zero hb' hc')
    (sub_divisors_eq_ord_ratio (W := D) ha' hc' (add_zero _) (add_zero _))
    (sub_divisors_eq_ord_ratio (W := D) hb' hc' (add_zero _) (add_zero _))
    h₁ (quotient_value_at_pole hq a c) (quotient_value_at_pole hq b c) h₂,
    mul_one, one_mul, div_eq_div_iff hc (sub_ne_zero.mpr hmc), mul_comm (m - b)]

/-- The cyclic ratio test is the equality of two products of three section values. -/
theorem cyclicAt_iff_evalAtPoint {W D E H T : Divisor K F} {α β γ : LSpace W}
    (hα : α.val ≠ 0) (hβ : β.val ≠ 0) (hγ : γ.val ≠ 0)
    (hd : D + T = divOf α.val + W) (he : E + T = divOf β.val + W)
    (hh : H + T = divOf γ.val + W)
    (hcP : evalAtPoint W P γ ≠ 0) (hcQ : evalAtPoint W Q γ ≠ 0)
    (hcR : evalAtPoint W R γ ≠ 0) :
    CyclicAt D E H P Q R ↔
      evalAtPoint W P α * evalAtPoint W Q β * evalAtPoint W R γ =
        evalAtPoint W Q α * evalAtPoint W R β * evalAtPoint W P γ := by
  rw [cyclicAt_iff_of_values (div_ne_zero hα hγ) (div_ne_zero hβ hγ)
    (sub_divisors_eq_ord_ratio hα hγ hd hh) (sub_divisors_eq_ord_ratio hβ hγ he hh)
    (hasValue_ratio_of_evalAtPoint P α γ hcP) (hasValue_ratio_of_evalAtPoint Q α γ hcQ)
    (hasValue_ratio_of_evalAtPoint Q β γ hcQ) (hasValue_ratio_of_evalAtPoint R β γ hcR),
    div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hcP hcQ) (mul_ne_zero hcQ hcR),
    mul_comm (evalAtPoint W Q γ), ← mul_assoc, ← mul_assoc,
    mul_left_inj' hcQ]

end AlgebraicCurve.Divisor
