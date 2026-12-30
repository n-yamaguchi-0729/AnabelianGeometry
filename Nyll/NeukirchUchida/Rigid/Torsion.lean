/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.GroupTest

/-!
# Noncommuting images of a power conjugacy

There is no nonidentity involution fixing a square root of minus one. Thus a
nontrivial image of a pro-2 inertia generator fixing fourth roots cannot
commute with a conjugator whose exponent is nontrivial modulo a power of two.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero K] [IsAlgClosure K A]
    {σ τ : Gal(A/K)}

/-- An involution fixing the fourth roots is trivial. -/
theorem eq_one_of_square (h : Fixes τ 4) (he : τ ^ 2 = 1) : τ = 1 := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  refine AlgEquiv.ext fun x ↦ ?_
  change τ x = x
  by_contra hn
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x - τ x) (by decide : 0 < 2)
  have hy₀ : y ≠ 0 := fun e ↦ sub_ne_zero.mpr (Ne.symm hn) (by rw [← hy, e, zero_pow two_ne_zero])
  have hτ (u : A) : τ (τ u) = u := by
    rw [← AlgEquiv.mul_apply, ← sq, he, AlgEquiv.one_apply]
  let r := τ y / y
  have hr : r ^ 2 = -1 := by
    unfold r
    rw [div_pow, ← map_pow, hy, map_sub, hτ, ← neg_sub, neg_div,
      div_self (sub_ne_zero.mpr (Ne.symm hn))]
  have hf : τ r = r := h r (by rw [show 4 = 2 * 2 from rfl, pow_mul, hr, neg_sq, one_pow])
  have ht : τ y = r * y := (div_mul_cancel₀ _ hy₀).symm
  have eh := pow_apply_of_fixed_ratio ht hf 2
  rw [he, AlgEquiv.one_apply, hr, neg_one_mul] at eh
  exact units_ne_neg_self (Units.mk0 y hy₀) (Units.ext eh)

/-- No nonidentity automorphism fixing fourth roots has order dividing a power of two. -/
theorem pow_two_ne_one (h : Fixes τ 4) (hne : τ ≠ 1) (n : ℕ) : τ ^ (2 ^ n) ≠ 1 := by
  induction n with
  | zero => simpa only [pow_zero, pow_one] using hne
  | succ n ih =>
    rw [pow_succ, pow_mul]
    have hf : Fixes (τ ^ (2 ^ n)) 4 := by
      intro z hz
      exact pow_apply_of_fixed_ratio ((h z hz).trans (one_mul _).symm) (map_one τ) _ |>.trans
        (by rw [one_pow, one_mul])
    exact fun he ↦ ih (eq_one_of_square hf he)

/-- A power relation with nontrivial exponent stays nonabelian whenever its
pro-2 target fixes fourth roots and survives. -/
theorem not_commute {a m : ℕ} (h : PowerCongruence σ τ a (2 ^ m))
    (ha : ¬a ≡ 1 [MOD 2 ^ m]) (ht : IsPElement 2 τ) (hf : Fixes τ 4) (hne : τ ≠ 1) :
    ¬Commute σ τ := by
  intro hc
  have hd := pow_two_ne_one hf hne m
  apply hd
  refine AlgEquiv.ext fun x ↦ ?_
  obtain ⟨n, hn⟩ := ht ⟨MulAction.stabilizer Gal(A/K) x, stabilizer_isOpen_of_isIntegral x⟩
  have hper : MulAction.period τ x ∣ 2 ^ n := MulAction.pow_smul_eq_iff_period_dvd.mp hn
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hper
  obtain ⟨i, hi, he⟩ := h.exists_apply x
  rw [hc.eq, mul_inv_cancel_right] at he
  change τ ^ (2 ^ m) • x = x
  apply MulAction.pow_smul_eq_iff_period_dvd.mpr
  cases i with
  | zero =>
    rw [pow_zero, AlgEquiv.one_apply] at he
    have h₁ : MulAction.period τ x ∣ 1 := MulAction.pow_smul_eq_iff_period_dvd.mp
      (show τ ^ 1 • x = x by rw [pow_one]; exact he)
    exact h₁.trans (one_dvd _)
  | succ i =>
    rw [pow_succ', AlgEquiv.mul_apply, eq_comm, τ.injective.eq_iff] at he
    have hi' : MulAction.period τ x ∣ i := MulAction.pow_smul_eq_iff_period_dvd.mp he
    rw [hk] at hi' ⊢
    apply pow_dvd_pow
    by_contra! hl
    have : 2 ^ m ∣ i := (pow_dvd_pow 2 hl.le).trans hi'
    exact ha (hi.symm.trans (this.modEq_zero_nat.add_right 1))

end Nyll.NeukirchUchida.Rigid
