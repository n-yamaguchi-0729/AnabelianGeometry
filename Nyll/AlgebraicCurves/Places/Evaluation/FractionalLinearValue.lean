/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Value

/-!
# Fractional linear normalization at a pole

The existing value operations compute the value of an inverse translate at
a pole. This calculation is shared by finite-boundary minimal functions and
their generating family.
-/

@[expose] public section

namespace AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- An inverse translate still has value zero at a pole of the original function. -/
theorem HasValue.inv_sub_algebraMap_of_inv_zero {P : Place K F} {x : F}
    (h : P.HasValue x⁻¹ 0) (hx : x ≠ 0) (a : K) :
    P.HasValue ((x - algebraMap K F a)⁻¹) 0 := by
  have hinv : (x - algebraMap K F a)⁻¹ =
      x⁻¹ * (1 - algebraMap K F a * x⁻¹)⁻¹ := by
    have hden : 1 - algebraMap K F a * x⁻¹ = (x - algebraMap K F a) * x⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ hx]
    rw [hden, mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  have hden : P.HasValue (1 - algebraMap K F a * x⁻¹) 1 := by
    simpa only [mul_zero, sub_zero] using
      P.hasValue_one.sub ((P.hasValue_algebraMap a).mul h)
  rw [hinv]
  simpa only [inv_one, zero_mul] using h.mul (hden.inv one_ne_zero)

end AlgebraicCurve.Place
