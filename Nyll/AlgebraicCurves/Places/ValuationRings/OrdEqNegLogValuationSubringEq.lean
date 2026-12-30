/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import StacksFrontier.NumberTheory.Adeles.GlobalFunctionField.DedekindPlaces

/-!
# Place ord eq neg log of valuationSubring eq

An identification of valuation subrings expresses the order of a place as the negative logarithm
of the corresponding discrete valuation.
-/

@[expose] public section

namespace AlgebraicCurve.Place

theorem ord_eq_neg_log_of_valuationSubring_eq {K F : Type*}
  [Field K] [Field F] [Algebra K F] (v : Place K F) (w : Valuation F (WithZero
  (Multiplicative ℤ))) (hw : w.valuationSubring = v.toValuationSubring) {π : F} (hπ : w π =
  WithZero.exp (-1 : ℤ)) {f : F} (hf : f ≠ 0) : v.ord f = -WithZero.log (w f) := by
  have hsurj : Function.Surjective w := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, map_zero w⟩
    · refine ⟨π ^ (-WithZero.log a), ?_⟩
      rw [map_zpow₀, hπ, ← WithZero.exp_zsmul, zsmul_eq_mul, mul_neg_one,
        Int.cast_id, neg_neg, WithZero.exp_log ha]
  have heq : w = v.adicValuation :=
    Valuation.eq_of_valuationSubring_eq_of_surjective
      (hw.trans v.adicValuation_valuationSubring.symm) hsurj
      (v.heightOneSpectrum.valuation_surjective F)
  rw [heq, v.adicValuation_eq_exp_neg_ord hf, WithZero.log_exp, neg_neg]

end AlgebraicCurve.Place
