/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilOpposite
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionEvaluation

/-! # The opposite-ratio test in a pencil with a fixed divisor -/

public section

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [IsCurveOver K F]
  {W D D' E : Divisor K F}

/-- The common local frame cancels on taking a ratio of sections. -/
theorem hasValue_ratio_of_evalAtPoint (P : Place K F) (α β : LSpace W)
    (hb : evalAtPoint W P β ≠ 0) :
    P.HasValue (α.val / β.val) (evalAtPoint W P α / evalAtPoint W P β) := by
  have h := quotient_value (evalAtPoint_value P α) (evalAtPoint_value P β) hb
  rwa [mul_div_mul_left _ _ (local_weight W P).1] at h

/-- A common fixed part cancels on subtracting zero divisors.
The statement uses the original evaluations in the complete system. -/
theorem oppositeAt_iff_evalAtPoint {α β : LSpace W} {P Q : Place K F}
    (hα : α.val ≠ 0) (hβ : β.val ≠ 0)
    (hd : D + E = divOf α.val + W) (hd' : D' + E = divOf β.val + W)
    (haP : evalAtPoint W P α ≠ 0) (haQ : evalAtPoint W Q α ≠ 0)
    (hbP : evalAtPoint W P β ≠ 0) (hbQ : evalAtPoint W Q β ≠ 0) :
    OppositeAt D D' P Q ↔
      evalAtPoint W P α / evalAtPoint W Q α =
        -(evalAtPoint W P β / evalAtPoint W Q β) := by
  have ho (v : Place K F) : (D - D') v = v.ord (α.val / β.val) := by
    rw [← add_sub_add_right_eq_sub D D' E, hd, hd', add_sub_add_right_eq_sub,
      sub_apply, divOf_coeff, divOf_coeff, div_eq_mul_inv,
      v.ord_mul hα (inv_ne_zero hβ), v.ord_inv, sub_eq_add_neg]
  rw [oppositeAt_iff_of_values (div_ne_zero hα hβ) ho
    (hasValue_ratio_of_evalAtPoint P α β hbP) (hasValue_ratio_of_evalAtPoint Q α β hbQ)
    (div_ne_zero haP hbP)]
  rw [← neg_div, div_eq_div_iff hbQ hbP, neg_mul, ← neg_div,
    div_eq_div_iff haQ hbQ, neg_mul, mul_comm (evalAtPoint W Q α)]
  rw [eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm]

end AlgebraicCurve.Divisor
