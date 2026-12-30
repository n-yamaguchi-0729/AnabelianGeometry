/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Exponents
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # The sign of the common exponent and cancellation on an algebraic closure -/

public section

namespace Nyll.NeukirchUchida.Positive

open Polynomial Filter

variable {A : Type*} [Field A]

private theorem inverse_not_additive [Infinite A]
    (h : ∀ x : A, x ≠ 0 → x + 1 ≠ 0 → x⁻¹ + 1 = (x + 1)⁻¹) : False := by
  have h₃ := eventually_eval_ne_zero_cofinite (X_pow_sub_C_ne_zero (n := 3) (by decide) (1 : A))
  obtain ⟨x, hx, h₁, h₃⟩ := ((eventually_cofinite_ne (0 : A)).and
    ((eventually_cofinite_ne (-1 : A)).and h₃)).exists
  have hs : x + 1 ≠ 0 := mt eq_neg_of_add_eq_zero_left h₁
  have he := h x hx hs
  field_simp at he
  apply h₃
  rw [eval_sub, eval_pow, eval_X, eval_C]
  calc
    x ^ 3 - 1 = (x - 1) * ((1 + x) * (x + 1) - x) := by ring
    _ = 0 := by rw [he, sub_self, mul_zero]

variable {p : ℕ} [Fact p.Prime] [CharP A p] [IsAlgClosed A] {σ : A ≃+* A}

private theorem exclude_negative {i j : ℕ}
    (h : ∀ x : A, x ≠ 0 → σ x ^ p ^ i = (x ^ p ^ j)⁻¹) : False := by
  apply inverse_not_additive (A := A)
  intro x hx hs
  apply iterateFrobenius_inj A p j
  have he := h _ hs
  rw [map_add, map_one, add_pow_expChar_pow, one_pow, h _ hx] at he
  rw [iterateFrobenius_def, add_pow_expChar_pow, inv_pow, one_pow, he,
    iterateFrobenius_def, inv_pow]

/-- Cancel the common prime-to-characteristic factor using surjectivity of powers.
The opposite sign would make inversion additive. -/
theorem Exponents.frobenius {d r : ℤ} (h : Exponents p σ d r) (hd : d ≠ 0)
    (he : ∀ x : A, x ≠ 0 → σ x ^ d = x ^ r) :
    ∃ i j : ℕ, ∀ x : A, σ x ^ p ^ i = x ^ p ^ j := by
  obtain ⟨i, j, m, hm, hi, hj⟩ := h.normalize hd
  have ha : (∀ x : A, x ≠ 0 → σ x ^ p ^ i = x ^ p ^ j) ∨
      (∀ x : A, x ≠ 0 → σ x ^ p ^ i = (x ^ p ^ j)⁻¹) := by
    have hsign : (∀ x : A, x ≠ 0 → σ x ^ (p ^ i * m) = x ^ (p ^ j * m)) ∨
        (∀ x : A, x ≠ 0 → σ x ^ (p ^ i * m) = (x ^ (p ^ j * m))⁻¹) := by
      rcases Int.natAbs_eq_iff.mp hi with h₁ | h₁ <;>
        rcases Int.natAbs_eq_iff.mp hj with h₂ | h₂
      · exact Or.inl fun x hx ↦ by simpa only [h₁, h₂, zpow_natCast] using he x hx
      · exact Or.inr fun x hx ↦ by simpa only [h₁, h₂, zpow_neg, zpow_natCast] using he x hx
      · exact Or.inr fun x hx ↦ by
          simpa only [h₁, h₂, zpow_neg, zpow_natCast, inv_inv] using congrArg Inv.inv (he x hx)
      · exact Or.inl fun x hx ↦ by
          simpa only [h₁, h₂, zpow_neg, zpow_natCast, inv_inj] using he x hx
    apply hsign.imp <;> intro h' x hx <;>
      obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.pos_of_ne_zero hm) <;>
      have hz : z ≠ 0 := fun e ↦ hx (by rw [e, zero_pow hm]) <;>
      simpa only [map_pow, pow_mul'] using h' z hz
  refine ⟨i, j, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · rw [hx, map_zero, zero_pow (expChar_pow_pos A p i).ne',
      zero_pow (expChar_pow_pos A p j).ne']
  exact ha.resolve_right exclude_negative x hx

end Nyll.NeukirchUchida.Positive
