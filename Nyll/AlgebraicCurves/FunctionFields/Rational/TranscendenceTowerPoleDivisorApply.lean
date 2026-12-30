/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Degree.PoleData
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps

/-! # Orders of the coordinate pole divisor -/

@[expose] public section

namespace AlgebraicCurve

theorem TranscendenceTower.poleDivisor_apply
    {K E F : Type*} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
    [Algebra.IsSeparable E F] [HasPrincipalDivisors K F]
    (T : TranscendenceTower K E F) (w : Place K F) :
    T.poleDivisor w = (w.ramificationIndex E : ℤ) * (Finsupp.single T.v 1) (w.restrict E) := by
  classical
  change Divisor.pullback F (Finsupp.single T.v 1) w = _
  by_cases hw : w.restrict E = T.v
  · rw [Divisor.pullback_single_apply_of_restrict_eq hw, hw, Finsupp.single_eq_same,
      one_mul, mul_one]
  · rw [Divisor.pullback_single_apply_of_restrict_ne hw, Finsupp.single_eq_of_ne hw,
      mul_zero]

end AlgebraicCurve
