/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Degree.PoleData
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg

/-! # Degree of the coordinate pole divisor -/

@[expose] public section

namespace AlgebraicCurve

theorem TranscendenceTower.degree_poleDivisor_eq_finrank
    {K E F : Type*} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
    [FiniteDimensional E F] [Algebra.IsSeparable E F] [HasPrincipalDivisors K F]
    (T : TranscendenceTower K E F) :
    Divisor.degree T.poleDivisor = (Module.finrank E F : ℤ) := by
  have : SumRamificationInertia K E F :=
    ⟨fun v => Place.sum_ramificationIndex_mul_inertiaDeg v⟩
  have : FundamentalIdentity K E F := instFundamentalIdentityOfSumRamificationInertia
  have hdegree : Divisor.degree (Finsupp.single T.v (1 : ℤ)) = 1 := by
    rw [Divisor.degree_single, T.hvdeg, Nat.cast_one, one_mul]
  rw [TranscendenceTower.poleDivisor]
  simpa only [hdegree, mul_one] using Divisor.degree_pullback_single (F' := F) T.v 1

end AlgebraicCurve
