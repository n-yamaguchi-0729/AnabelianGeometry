/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.TwoPointDivisorRatios

/-!
# Ratios of fibers with a common pole

The function comparing two finite fibers specializes to the quotient
of their parameters at a zero and to one at a pole.
-/

public section

namespace AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  {p q : Place K F} {x : F}

open IsLocalRing

/-- At a pole of a rational function, the inverse takes value zero. -/
theorem hasValue_inv_zero_of_pole (h : q.ord x < 0) : q.HasValue x⁻¹ 0 := by
  rw [hasValue_iff_vanishesAt_sub, map_zero, sub_zero, vanishesAt_iff, ord_inv]
  exact Or.inr (neg_pos.mpr h)

/-- Comparing the fiber of a scalar with the fiber of one, at a zero. -/
theorem hasValue_ratio_at_zero (h : p.HasValue x 0) (a : K) :
    p.HasValue ((x - algebraMap K F a) / (x - algebraMap K F 1)) a := by
  have hn : (0 : K) - 1 ≠ 0 := sub_ne_zero.mpr zero_ne_one
  have he := (h.sub (p.hasValue_algebraMap a)).mul ((h.sub (p.hasValue_algebraMap 1)).inv hn)
  simpa only [div_eq_mul_inv, zero_sub, inv_neg, inv_one, neg_mul_neg, mul_one] using he

/-- At the common pole the two leading coefficients cancel. -/
theorem hasValue_ratio_at_pole (h : q.ord x < 0) (a : K) :
    q.HasValue ((x - algebraMap K F a) / (x - algebraMap K F 1)) 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [ord_zero] at h
    exact lt_irrefl _ h
  have hv := hasValue_inv_zero_of_pole h
  have ha (t : K) : q.HasValue ((x - algebraMap K F t) * x⁻¹) 1 := by
    rw [sub_mul, mul_inv_cancel₀ hx]
    simpa only [mul_zero, sub_zero] using
      q.hasValue_one.sub ((q.hasValue_algebraMap t).mul hv)
  have he := (ha a).mul ((ha 1).inv one_ne_zero)
  rw [← div_eq_mul_inv, mul_div_mul_right _ _ (inv_ne_zero hx), inv_one, mul_one] at he
  exact he

end AlgebraicCurve.Place
