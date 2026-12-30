/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Discrete valuations and Kummer classes

A unit exponent modulo each positive integer preserves divisibility of the
additive order by that integer. This determines its absolute value.
-/

public section

namespace Nyll.NeukirchUchida

open WithZero

private lemma dvd_of_pos_dvd {m l : ℕ} (h : ∀ n : ℕ, n ≠ 0 → n ∣ m → n ∣ l) : m ∣ l := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact zero_dvd_iff.mpr (Nat.eq_zero_of_dvd_of_lt
      (h (l + 1) (Nat.succ_ne_zero _) (dvd_zero _)) (Nat.lt_succ_self l))
  exact h m hm dvd_rfl

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ n : ℕ, n ≠ 0 → ∃ a : ℕ, a.Coprime n ∧ ∃ z : K, y = z ^ n * x ^ a)

include hx hy h

/-- The Kummer constraint determines the absolute value of the additive order. -/
theorem natAbs_log_eq_of_kummer : (log (v x)).natAbs = (log (v y)).natAbs := by
  have hdvd (n : ℕ) (hn : n ≠ 0) : n ∣ (log (v x)).natAbs ↔ n ∣ (log (v y)).natAbs := by
    obtain ⟨a, ha, z, hz⟩ := h n hn
    have hz' : v (z ^ n) ≠ 0 := v.ne_zero_iff.mpr (left_ne_zero_of_mul (hz ▸ hy))
    rw [← Int.natCast_dvd, ← Int.natCast_dvd, hz, map_mul,
      log_mul hz' (v.ne_zero_iff.mpr (pow_ne_zero a hx)), map_pow, map_pow, log_pow, log_pow,
      nsmul_eq_mul, nsmul_eq_mul, dvd_add_right (dvd_mul_right _ _),
      ha.symm.isCoprime.dvd_mul_left_iff]
  exact Nat.dvd_antisymm (dvd_of_pos_dvd fun n hn ↦ (hdvd n hn).mp)
    (dvd_of_pos_dvd fun n hn ↦ (hdvd n hn).mpr)

/-- The two valuations agree if both elements belong to the valuation ring. -/
theorem valuation_eq_of_kummer (hxy : v x ≤ 1) (hy' : v y ≤ 1) : v x = v y := by
  have hx' := v.ne_zero_iff.mpr hx
  have hy₀ := v.ne_zero_iff.mpr hy
  have hn := natAbs_log_eq_of_kummer v hx hy h
  rw [← log_le_log hx' one_ne_zero, log_one] at hxy
  rw [← log_le_log hy₀ one_ne_zero, log_one] at hy'
  rw [← exp_log hx', ← exp_log hy₀, show log (v x) = log (v y) by omega]

end Nyll.NeukirchUchida
