/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Auxiliary odd primes for the vertical place test

A prime divisor of `q (2 N!)² - 1` exceeds `N` and makes `q` a nonzero
square modulo that prime. Only the resulting half-exponent congruence
is needed below.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

/-- There are arbitrarily large odd primes at which the given positive integer
satisfies the half-exponent congruence. -/
theorem vertical_prime {q : ℕ} (hq : 0 < q) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ N < p ∧ q ^ ((p - 1) / 2) ≡ 1 [MOD p] := by
  let a := 2 * Nat.factorial N
  have ha : 2 ≤ a := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have hb : 4 ≤ q * a ^ 2 := (Nat.pow_le_pow_left ha 2).trans
    (Nat.le_mul_of_pos_left _ hq)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show q * a ^ 2 - 1 ≠ 1 by omega)
  have hc : q * a ^ 2 ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega)).mpr hd).symm
  have hn : ¬p ∣ a := by
    intro h
    have he := (show p ∣ q * a ^ 2 from dvd_mul_of_dvd_right
      (dvd_pow h two_ne_zero) _).modEq_zero_nat
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hc.symm.trans he))
  have hp₂ : 2 < p := hp.two_le.lt_of_ne (fun e ↦ hn (e ▸ dvd_mul_right 2 _))
  have hN : N < p := lt_of_not_ge fun h ↦ hn
    ((Nat.dvd_factorial hp.pos h).trans (dvd_mul_left _ 2))
  refine ⟨p, hp, hp₂, hN, ?_⟩
  have h₁ := hc.pow ((p - 1) / 2)
  have h₂ := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr hn).symm
  have hd₂ : 2 ∣ p - 1 := (hp.even_sub_one hp₂.ne').two_dvd
  rw [mul_pow, ← pow_mul, Nat.mul_div_cancel' hd₂, one_pow] at h₁
  simpa only [mul_one] using ((h₂.mul_left (q ^ ((p - 1) / 2))).symm.trans h₁)

end Nyll.NeukirchUchida.Rigid
