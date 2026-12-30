/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.RingTheory.Valuation.Discrete.Basic

/-! # Discrete valuations of a factorial domain -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Divisors

open WithZero UniqueFactorizationMonoid
open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {q : R}

/-- The valuation attached to a prime element, in multiplicative notation. -/
def onRing (hq : Prime q) : Valuation R ℤᵐ⁰ := by
  classical
  refine { toFun := fun a ↦ if a = 0 then 0 else exp (-(multiplicity q a : ℤ))
           map_zero' := ite_eq_left rfl
           map_one' := ?_
           map_mul' := ?_
           map_add_le_max' := ?_ }
  · rw [ite_eq_right one_ne_zero,
      multiplicity_eq_zero_of_not_dvd (mt isUnit_of_dvd_one hq.not_isUnit),
      Nat.cast_zero, neg_zero, exp_zero]
  · intro a b
    by_cases ha : a = 0
    · rw [ha, zero_mul, ite_eq_left rfl, zero_mul]
    by_cases hb : b = 0
    · rw [hb, mul_zero, ite_eq_left rfl, mul_zero]
    have h := FiniteMultiplicity.of_prime_left hq (mul_ne_zero ha hb)
    rw [ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb, multiplicity_mul hq h,
      Nat.cast_add, neg_add, exp_add]
  intro a b
  by_cases ha : a = 0
  · rw [ha, zero_add]
    exact le_sup_right
  by_cases hb : b = 0
  · rw [hb, add_zero]
    exact le_sup_left
  by_cases h : a + b = 0
  · rw [ite_eq_left h]
    exact zero_le
  have hm : min (multiplicity q a) (multiplicity q b) ≤ multiplicity q (a + b) := by
    have e := min_le_emultiplicity_add (p := q) (a := a) (b := b)
    rw [(FiniteMultiplicity.of_prime_left hq ha).emultiplicity_eq_multiplicity,
      (FiniteMultiplicity.of_prime_left hq hb).emultiplicity_eq_multiplicity,
      (FiniteMultiplicity.of_prime_left hq h).emultiplicity_eq_multiplicity,
      min_le_iff, ENat.natCast_le_natCast, ENat.natCast_le_natCast] at e
    exact min_le_iff.mpr e
  rw [ite_eq_right h, ite_eq_right ha, ite_eq_right hb, le_max_iff, exp_le_exp, exp_le_exp]
  omega

theorem onRing_apply (hq : Prime q) {a : R} (ha : a ≠ 0) :
    onRing hq a = exp (-(multiplicity q a : ℤ)) := by
  classical
  exact ite_eq_right ha

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- Prime-element valuation on the fraction field. -/
def primeVal (hq : Prime q) : Valuation K ℤᵐ⁰ :=
  (onRing hq).extendToLocalization (S := R⁰) (fun a ha ↦
    show onRing hq a ≠ 0 from (onRing_apply hq (nonZeroDivisors.ne_zero ha)).trans_ne exp_ne_zero) K

theorem primeVal_apply (hq : Prime q) {a : R} (ha : a ≠ 0) :
    primeVal K hq (algebraMap R K a) = exp (-(multiplicity q a : ℤ)) := by
  exact (Valuation.extendToLocalization_apply_map_apply (onRing hq) (S := R⁰)
    (fun b hb ↦ show onRing hq b ≠ 0 from
      (onRing_apply hq (nonZeroDivisors.ne_zero hb)).trans_ne exp_ne_zero) K a).trans
    (onRing_apply hq ha)

theorem primeVal_unit_iff (hq : Prime q) {a : R} (ha : a ≠ 0) :
    primeVal K hq (algebraMap R K a) = 1 ↔ ¬q ∣ a := by
  rw [primeVal_apply K hq ha, ← exp_zero (M := ℤ), exp_inj, neg_eq_zero, Nat.cast_eq_zero,
    multiplicity_eq_zero (FiniteMultiplicity.of_prime_left hq ha)]

theorem primeVal_prime (hq : Prime q) :
    primeVal K hq (algebraMap R K q) = exp (-1) := by
  rw [primeVal_apply K hq hq.ne_zero, multiplicity_self
    (FiniteMultiplicity.of_prime_left hq hq.ne_zero), Nat.cast_one]

end Nyll.NeukirchUchida.Divisors
