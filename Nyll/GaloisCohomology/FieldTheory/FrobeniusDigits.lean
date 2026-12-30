/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Basic

/-! # Reading an isolated coefficient modulo the order of a finite field's units -/

public section

namespace GaloisCohomology

/-- In a congruence modulo `q^m - 1`, a block of `n` vacant positions on
either side of the constant coefficient prevents cancellation with that
coefficient, provided the block is longer than the carry. -/
theorem eq_zero_of_sparse_congruence {ι : Type*} [Fintype ι]
    {q n m : ℕ} (hq : 1 < q) (hm : n ≤ m) (b : ℤ) (a : ι → ℤ) (r : ι → ℕ)
    (hsmall : b.natAbs + (∑ i, (a i).natAbs) + 1 < q ^ n)
    (hr : ∀ i, n ≤ r i ∧ r i + n ≤ m)
    (h : ((q ^ m - 1 : ℕ) : ℤ) ∣ b + ∑ i, a i * (q : ℤ) ^ r i) :
    b = 0 := by
  have hq' : 0 < q := Nat.lt_trans Nat.zero_lt_one hq
  let T := ∑ i, a i * (q : ℤ) ^ r i
  have hT : T.natAbs ≤ (∑ i, (a i).natAbs) * q ^ (m - n) := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq'
      (Nat.le_sub_of_add_le (hr i).2))
  have hbound : (b + T).natAbs + 1 < q ^ m := by
    have hb := Int.natAbs_add_le b T
    have he := Nat.mul_lt_mul_of_pos_right hsmall (Nat.pow_pos (n := m - n) hq')
    rw [← pow_add, Nat.add_sub_of_le hm, Nat.add_mul, Nat.add_mul, one_mul] at he
    have hl := Nat.le_mul_of_pos_right b.natAbs (Nat.pow_pos (n := m - n) hq')
    have hpos := Nat.pow_pos (n := m - n) hq'
    omega
  have heq : b + T = 0 := by
    by_contra hne
    have hd : q ^ m - 1 ∣ (b + T).natAbs := Int.natCast_dvd.mp h
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd
    omega
  have hdT : (q : ℤ) ^ n ∣ T := by
    apply Finset.dvd_sum
    exact fun i _ ↦ dvd_mul_of_dvd_right (pow_dvd_pow _ (hr i).1) _
  have hdb : (q : ℤ) ^ n ∣ b := (dvd_add_left hdT).mp (heq.symm ▸ dvd_zero _)
  by_contra hb
  rw [← Nat.cast_pow] at hdb
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natCast_dvd.mp hdb)
  omega

end GaloisCohomology
