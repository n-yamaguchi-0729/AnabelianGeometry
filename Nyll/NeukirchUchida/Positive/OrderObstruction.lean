/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.Data.Nat.ModEq
public import Mathlib.RingTheory.Int.Basic

/-! # An integral obstruction to lifting cyclic characters -/

public section

namespace Nyll.NeukirchUchida.Positive

open WithZero

variable {ℓ s r a : ℕ}

private theorem prime_cancel {p u v : ℤ} (hp : Prime p) (hu : ¬p ^ s ∣ u)
    (h : p ^ (s + r) ∣ u * v) : p ^ r ∣ v := by
  induction s generalizing u with
  | zero => exact False.elim (hu (by rw [pow_zero]; exact one_dvd _))
  | succ s ih =>
    by_cases hd : p ∣ u
    · obtain ⟨w, rfl⟩ := hd
      rw [pow_succ', mul_dvd_mul_iff_left hp.ne_zero] at hu
      rw [Nat.succ_add, pow_succ', mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at h
      exact ih hu h
    exact (pow_dvd_pow p (Nat.le_add_left r (s + 1))).trans (hp.pow_dvd_of_dvd_mul_left _ hd h)

/-- If two congruences arise from a lift and the original order is
nonzero modulo the small power, the exponent acts trivially up to the
difference of the two levels. -/
theorem exponent_congruent {E : Type*} [Field E] (v : E →* ℤᵐ⁰) (hp : ℓ.Prime)
    {x y b c t : E} (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0)
    (hv : v t = v y) (hn : ¬(ℓ : ℤ) ^ s ∣ log (v x))
    (hb : y = b ^ ℓ ^ s * x) (hc : t = c ^ ℓ ^ (s + r) * y ^ a) :
    a ≡ 1 [MOD ℓ ^ r] := by
  have nz {u : E} (hu : u ≠ 0) : v u ≠ 0 := ((isUnit_iff_ne_zero.mpr hu).map v).ne_zero
  have hn' : ¬(ℓ : ℤ) ^ s ∣ log (v y) := by
    have he := congrArg (fun j ↦ log (v j)) hb
    change log (v y) = log (v (b ^ ℓ ^ s * x)) at he
    rw [map_mul, log_mul (nz (left_ne_zero_of_mul (hb ▸ hy))) (nz hx),
      map_pow, log_pow, nsmul_eq_mul, Nat.cast_pow] at he
    rw [he, dvd_add_right (dvd_mul_right _ _)]
    exact hn
  have ht' : c ^ ℓ ^ (s + r) * y ^ a ≠ 0 := hc ▸ ht
  rw [hc, map_mul] at hv
  have he := congrArg log hv
  rw [log_mul (nz (left_ne_zero_of_mul ht')) (nz (pow_ne_zero _ hy)), map_pow, map_pow,
    log_pow, log_pow, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow] at he
  rw [Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_one]
  have hp' : Prime (ℓ : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  apply prime_cancel hp' hn'
  refine ⟨log (v c), ?_⟩
  rw [mul_sub, mul_one, mul_comm _ (a : ℤ), sub_eq_iff_eq_add]
  exact he.symm

end Nyll.NeukirchUchida.Positive
