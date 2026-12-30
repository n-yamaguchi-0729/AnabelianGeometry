/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Natural-valued absolute values and large spacings

A nontrivial natural-valued absolute value gives arbitrarily large
powers of a prime avoiding any prescribed nonzero element. The argument
works for the ordinary absolute value on the integers and the exponential
degree on a polynomial ring.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

variable {R : Type*} [CommRing R] [Nontrivial R] (v : AbsoluteValue R ℕ)

/-- A natural-valued absolute value is unchanged by negation. -/
theorem height_neg (a : R) : v (-a) = v a := by
  have h : v (-1) = 1 := Nat.isUnit_iff.mp (isUnit_one.neg.map v)
  rw [← neg_one_mul a, map_mul, h, one_mul]

omit [Nontrivial R] in
/-- Triangle inequality for a finite family. -/
theorem height_sum_le {α : Type*} (s : Finset α) (f : α → R) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (v.add_le ..).trans (Nat.add_le_add_left ih _)

/-- A power of any element of absolute value greater than one gives
spacing beyond any prescribed threshold. -/
theorem exists_large_spacing {p : R} (hp : 1 < v p) (T : ℕ) :
    ∃ (m : ℕ) (t : R), t = p ^ (m + 1) ∧ T < v t := by
  refine ⟨T, p ^ (T + 1), rfl, ?_⟩
  rw [map_pow]
  exact (Nat.lt_succ_self _).trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp _))

variable [UniqueFactorizationMonoid R]

private theorem exists_large_prime_factor (x : R) (hx : 1 < v x) :
    ∃ p : R, Prime p ∧ 1 < v p ∧ p ∣ x := by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    rw [map_zero] at hx
    exact (Nat.not_lt_zero _ hx).elim
  | h₂ x hu =>
    rw [Nat.isUnit_iff.mp (hu.map v)] at hx
    exact (lt_irrefl _ hx).elim
  | h₃ x p _ hp ih =>
    by_cases h : 1 < v p
    · exact ⟨p, hp, h, dvd_mul_right _ _⟩
    rw [map_mul] at hx
    have h' : v p * v x ≤ v x := by
      simpa only [one_mul] using Nat.mul_le_mul_right (v x) (not_lt.mp h)
    obtain ⟨q, hq, hq', hd⟩ := ih (hx.trans_le h')
    exact ⟨q, hq, hq', dvd_mul_of_dvd_right hd p⟩

/-- A prime of absolute value greater than one can be chosen coprime to
any nonzero element of the coefficient ring. -/
theorem exists_large_prime_coprime (hv : ∃ w, 1 < v w) {r : R} (hr : r ≠ 0) :
    ∃ p : R, Prime p ∧ 1 < v p ∧ IsCoprime p r := by
  obtain ⟨w, hw⟩ := hv
  have h₁ : 4 ≤ v (r * w ^ 2) := by
    rw [map_mul, map_pow]
    exact (Nat.pow_le_pow_left hw 2).trans (Nat.le_mul_of_pos_left _ (v.pos hr))
  have h₂ := v.add_le (1 + r * w ^ 2) (-1)
  rw [add_comm (1 : R), add_assoc, add_neg_cancel, add_zero, height_neg, map_one] at h₂
  have h₃ : 1 < v (1 + r * w ^ 2) := by
    rw [add_comm]
    omega
  obtain ⟨p, hp, hp', hd⟩ := exists_large_prime_factor v _ h₃
  exact ⟨p, hp, hp', (isCoprime_one_left.add_mul_left_left _).of_isCoprime_of_dvd_left hd⟩

end HilbertianFields.IntegralSpecialization
