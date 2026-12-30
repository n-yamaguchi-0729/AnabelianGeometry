/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.GCD

/-! # Cancelling ramification with prime-to-characteristic exponents -/

public section

namespace Nyll.NeukirchUchida.Positive

open Module WithZero

variable {E : Type*} [Field E]

/-- One exponent, independent of the element and the valuation, brings all
values of a finite extension into the value group of its base field. -/
theorem valuation_power_down (R : Type*) [Field R] [Algebra R E] [FiniteDimensional R E]
    (U : ValuationSubring E) (b : Eˣ) :
    ∃ z : R, U.valuation (algebraMap R E z) = U.valuation b ^ (finrank R E).factorial := by
  obtain ⟨k, z, hk, hle, hz⟩ :=
    U.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := R) (b : E))
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hk (hle.trans (minpoly.natDegree_le _))
  exact ⟨z ^ m, by rw [map_pow, map_pow, hm, pow_mul, hz]⟩

variable {R : Type*} [Field R] [Algebra R E] [FiniteDimensional R E]
    {v : Valuation R ℤᵐ⁰} {W : ValuationSubring E}

private theorem scaled_order_dvd
    (hw : W.comap (algebraMap R E) = v.valuationSubring)
    (x : Rˣ) (b : Eˣ) (m : ℕ)
    (h : W.valuation (algebraMap R E x) = W.valuation b ^ m) :
    (m : ℤ) ∣ ((finrank R E).factorial : ℤ) * log (v x) := by
  obtain ⟨z, hz⟩ := valuation_power_down R W b
  have he : (W.valuation.comap (algebraMap R E)).IsEquiv v :=
    (W.valuation_comap_isEquiv _).trans (by
      rw [hw]
      exact v.isEquiv_valuation_valuationSubring.symm)
  have hv : v ((x : R) ^ (finrank R E).factorial) = v (z ^ m) := by
    apply he.eq_iff.mp
    change W.valuation (algebraMap R E ((x : R) ^ (finrank R E).factorial)) =
      W.valuation (algebraMap R E (z ^ m))
    simp only [map_pow, h, hz]
    exact pow_right_comm _ _ _
  have hl := congrArg log hv
  rw [map_pow, map_pow, log_pow, log_pow, nsmul_eq_mul, nsmul_eq_mul] at hl
  exact ⟨_, hl⟩

/-- The part of the factorial prime to the characteristic suffices as an
auxiliary multiplier. The characteristic powers cancel by coprimality. -/
theorem primeTo_order_downstairs (p : ℕ) [hp : Fact p.Prime]
    (hw : W.comap (algebraMap R E) = v.valuationSubring) :
    ∃ e : ℕ, p.Coprime e ∧ ∀ n : ℕ, p.Coprime n → ∀ (x : Rˣ) (b : Eˣ) (m : ℕ),
      W.valuation (algebraMap R E x) ^ p ^ m = W.valuation b ^ (n * e) →
        (n : ℤ) ∣ log (v x) := by
  obtain ⟨r, e, hep, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.factorial_pos (finrank R E)).ne' p hp.out.ne_one
  have he : e ≠ 0 := by
    rintro rfl
    exact hep (dvd_zero _)
  refine ⟨e, hp.out.coprime_iff_not_dvd.mpr hep, fun n hn x b m hb ↦ ?_⟩
  have hd := scaled_order_dvd hw (x ^ p ^ m) b (n * e) (by
    rw [Units.val_pow_eq_pow_val, map_pow, map_pow]
    exact hb)
  rw [Units.val_pow_eq_pow_val, map_pow, log_pow, nsmul_eq_mul, Int.natCast_dvd,
    Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, hD,
    mul_comm (p ^ r) e, mul_assoc, ← mul_assoc (p ^ r), ← pow_add, mul_comm n e] at hd
  rw [Int.natCast_dvd]
  exact (hn.symm.pow_right (r + m)).dvd_of_dvd_mul_left
    ((Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero he)).mp hd)

end Nyll.NeukirchUchida.Positive
