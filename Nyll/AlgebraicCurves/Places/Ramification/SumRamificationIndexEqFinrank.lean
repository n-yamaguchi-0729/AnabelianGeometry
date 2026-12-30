/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg
public import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegEqOneIsRational

/-! # Total multiplicity of a fibre of rational places -/

@[expose] public section

namespace AlgebraicCurve.Place

theorem sum_ramificationIndex_eq_finrank {K F F' : Type*} [Field K]
  [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [HasPrincipalDivisors K F'] (v : Place K F)
  (hv : v.IsRational) (hrat : ∀ w ∈ v.fiber F', Place.IsRational w) : ∑ w ∈ v.fiber F',
  (w.ramificationIndex F : ℤ) = (Module.finrank F F' : ℤ) := by
  have : SumRamificationInertia K F F' :=
    ⟨fun u => u.sum_ramificationIndex_mul_inertiaDeg (F' := F')⟩
  have : FundamentalIdentity K F F' := instFundamentalIdentityOfSumRamificationInertia
  calc
    _ = Divisor.degree (Divisor.pullback F' (Finsupp.single v (1 : ℤ))) := by
      rw [Divisor.pullback_single, map_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Divisor.degree_single, Place.deg_eq_one_of_isRational (hrat w hw),
        Nat.cast_one, one_mul, mul_one]
    _ = _ := by
      rw [Divisor.degree_pullback_single, Divisor.degree_single, Place.deg_eq_one_of_isRational hv,
        Nat.cast_one, one_mul, mul_one]

end AlgebraicCurve.Place
