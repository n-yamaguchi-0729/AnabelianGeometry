/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Roots

/-! # The Kummer character vanishes on differences of cyclotomic constants -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {σ τ : Gal(A/K)}
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

private theorem torsion_radical (ht : ∀ n : ℕ, Fixes τ (ℓ ^ n))
    {z : A} {m : ℕ} (hm : m ≠ 0) (hz : z ^ m = 1) (hf : τ (z ^ ℓ) = z ^ ℓ) :
    τ z = z := by
  obtain ⟨r, a, ha, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm ℓ hℓ.out.ne_one
  have hn : z ≠ 0 := by
    rintro rfl
    exact zero_ne_one ((zero_pow hm).symm.trans hz)
  rw [Nat.mul_comm, pow_mul] at hz
  have he : τ (z ^ a) = z ^ a := ht r _ hz
  have hd : orderOf (τ z / z) ∣ ℓ := orderOf_dvd_of_pow_eq_one (by
    rw [div_pow, ← map_pow, hf, div_self (pow_ne_zero _ hn)])
  have hd' : orderOf (τ z / z) ∣ a := orderOf_dvd_of_pow_eq_one (by
    rw [div_pow, ← map_pow, he, div_self (pow_ne_zero _ hn)])
  have h1 := Nat.dvd_gcd hd hd'
  rw [(hℓ.out.coprime_iff_not_dvd.mpr ha).gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff,
    div_eq_one_iff_eq hn] at h1
  exact h1

/-- In positive characteristic, the complement of a root of unity
has finite multiplicative order unless it is zero. Its prime radicals
are therefore fixed whenever the complement and the tower are fixed. -/
theorem fixes_complement {p : ℕ} [hp : Fact p.Prime] [CharP A p] (hne : ℓ ≠ p)
    (ht : ∀ n : ℕ, Fixes τ (ℓ ^ n)) {w z : A} {r : ℕ}
    (hw : w ^ ℓ ^ r = 1) (hz : z ^ ℓ = 1 - w) : τ z = z := by
  by_cases h₀ : z = 0
  · rw [h₀, map_zero]
  have hc : p.Coprime (ℓ ^ r) := ((Nat.coprime_primes hp.out hℓ.out).mpr hne.symm).pow_right r
  let t := (ℓ ^ r).totient
  have ht' : 0 < t := Nat.totient_pos.mpr (pow_pos hℓ.out.pos _)
  have hn : 1 < p ^ t := one_lt_pow₀ hp.out.one_lt ht'.ne'
  have he : (1 - w) ^ p ^ t = 1 - w := by
    rw [sub_pow_char_pow, one_pow, pow_eq_pow_of_modEq (Nat.ModEq.pow_totient hc) hw, pow_one]
  refine torsion_radical ht (m := ℓ * (p ^ t - 1))
    (Nat.mul_ne_zero hℓ.out.ne_zero (Nat.sub_ne_zero_of_lt hn)) ?_ ?_
  · rw [pow_mul]
    apply mul_right_cancel₀ (pow_ne_zero ℓ h₀)
    rw [← pow_succ, Nat.sub_add_cancel hn.le, hz, he, one_mul]
  · rw [hz, map_sub, map_one, ht r _ hw]

end Nyll.NeukirchUchida.Positive
