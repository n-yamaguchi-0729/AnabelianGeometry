/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Constants.MemRangeAlgebraMapIsAlgebraic

public import Nyll.AlgebraicCurves.Geometry.WeilReciprocity
public import Nyll.SchemeTheory.FunctionFields.MathlibFieldTheoryRatFuncImperfectionDegree
public import Nyll.SchemeTheory.FunctionFields.AlgebraIsSeparableFinrankFieldRangeFrobeniusEq
public import Nyll.AlgebraicCurves.Places.Orders.OrdNegTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
public import Nyll.AlgebraicCurves.Divisors.Evaluation

/-! # A separating root of a nonconstant rational function -/

public section

namespace AlgebraicCurve

/-- Among all positive roots choose one minimizing the absolute order at a fixed pole.
A further Frobenius root would have strictly smaller order there. -/
private theorem minimumRoot {K F : Type*} [Field K] [Field F] [Algebra K F]
    (p : ℕ) [hp : Fact p.Prime] [CharP F p] {g : F}
    (v : Place K F) (pole : v.ord g ≠ 0) :
    ∃ h : F, ∃ n : ℕ, n ≠ 0 ∧ g = h ^ n ∧ v.ord h ≠ 0 ∧ h ∉ (frobenius F p).fieldRange := by
  classical
  have ex : ∃ d : ℕ, ∃ h : F, ∃ n : ℕ, n ≠ 0 ∧ g = h ^ n ∧
      v.ord h ≠ 0 ∧ (v.ord h).natAbs = d :=
    ⟨_, g, 1, one_ne_zero, (pow_one g).symm, pole, rfl⟩
  obtain ⟨h, n, hn, power, nz, size⟩ := Nat.find_spec ex
  refine ⟨h, n, hn, power, nz, ?_⟩
  intro image
  obtain ⟨a, eq⟩ := RingHom.mem_fieldRange.mp image
  have factor : a ^ p = h := eq
  have ord : v.ord h = (p : ℤ) * v.ord a := by
    rw [← factor, ← zpow_natCast, Place.ord_zpow]
  have nonzero : v.ord a ≠ 0 := fun zero => nz (by rw [ord, zero, mul_zero])
  have smaller : (v.ord a).natAbs < Nat.find ex := by
    rw [← size, ord, Int.natAbs_mul, Int.natAbs_natCast]
    exact lt_mul_left (Int.natAbs_pos.mpr nonzero) hp.out.one_lt
  exact Nat.find_min ex smaller
    ⟨a, p * n, mul_ne_zero hp.out.ne_zero hn, by rw [pow_mul, factor, ← power], nonzero, rfl⟩

theorem weilReciprocity_of_isAlgClosed (K F : Type*) [Field K] [IsAlgClosed
  K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
  [FiniteDimensional (RatFunc K) F] [HasPrincipalDivisors K F] : WeilReciprocity K F := by
  obtain ⟨p, char⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with prime | rfl
  · have : Fact p.Prime := ⟨prime⟩
    have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
    have : CharP (RatFunc K) p :=
      charP_of_injective_algebraMap (algebraMap K (RatFunc K)).injective p
    have : PerfectField K := IsAlgClosed.perfectField K
    have degree : Module.finrank (frobenius F p).fieldRange F = p :=
      (finrank_fieldRange_frobenius_eq_of_finiteDimensional (RatFunc K) F p).trans
        (RatFunc.finrank_fieldRange_frobenius K p)
    apply Reciprocity.ofSeparatingPowers
    intro g nonconstant
    have tr : Transcendental K g := fun h => nonconstant (mem_range_algebraMap_of_isAlgebraic h)
    have := FunctionField.finiteAtVariable K F
    have := finiteDimensional_adjoin_of_transcendental (algebraMap (RatFunc K) F RatFunc.X) tr
    obtain ⟨v, pole⟩ := Place.exists_ord_neg_of_transcendental_of_finiteDimensional g tr
    obtain ⟨h, n, hn, power, nz, primitive⟩ := minimumRoot p v pole.ne
    have nc : h ∉ Set.range (algebraMap K F) := by
      rintro ⟨c, rfl⟩
      exact nz (Place.ord_algebraMap v c)
    obtain ⟨φ, value⟩ := FunctionField.exists_ratFuncAlgHom_apply_X_eq nc
    have finite := FunctionField.finite_of_ratFuncAlgHom φ
    let alg := φ.toRingHom.toAlgebra
    refine ⟨alg, IsScalarTower.of_algHom φ, finite, ?_, n, hn, ?_⟩
    · refine @Algebra.IsSeparable.of_finrank_fieldRange_frobenius_eq
        (RatFunc K) F _ _ alg finite p _ _ degree RatFunc.X ?_
      change φ RatFunc.X ∉ (frobenius F p).fieldRange
      rwa [value]
    · change g = φ RatFunc.X ^ n
      rwa [value]
  · have : CharZero K := CharP.charP_to_charZero K
    exact weilReciprocity K F

end AlgebraicCurve
