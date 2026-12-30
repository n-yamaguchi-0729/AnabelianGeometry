/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.Group

/-! # Conjugacy within the wild kernel at a finite level -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {G T : Type*} [Group G] [Group T] {ℓ p : ℕ}
    [hℓ : Fact ℓ.Prime] [hp : Fact p.Prime]

private theorem fixed_point {X : Type*} [Finite X] {n : ℕ} (f : Equiv.Perm X)
    (hf : f ^ ℓ ^ n = 1) (h : ¬ℓ ∣ Nat.card X) : ∃ x, f x = x := by
  have hd := orderOf_dvd_of_pow_eq_one hf
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hℓ.out).mp hd
  have ha : IsPGroup ℓ (Subgroup.zpowers f) := IsPGroup.of_card ((Nat.card_zpowers f).trans hi)
  obtain ⟨x, hx⟩ := ha.nonempty_fixed_point_of_prime_not_dvd_card X h
  exact ⟨x, MulAction.mem_fixedPoints.mp hx ⟨f, Subgroup.mem_zpowers f⟩⟩

variable [Finite G]

/-- Two elements of ℓ-power order with equal image modulo a p-group
are conjugate. The conjugator can be taken in any subgroup containing
both elements and in the kernel simultaneously. -/
theorem conjugate_in_kernel (hne : ℓ ≠ p) (χ : G →* T) (hk : IsPGroup p χ.ker)
    (R : Subgroup G) {a b : G} (ha : a ∈ R) (hb : b ∈ R) (he : χ a = χ b)
    {n : ℕ} (ha' : a ^ ℓ ^ n = 1) (hb' : b ^ ℓ ^ n = 1) :
    ∃ c ∈ R, χ c = 1 ∧ c * b * c⁻¹ = a := by
  let H := R ⊓ χ.ker
  have hH : IsPGroup p H := hk.of_injective
    (Subgroup.inclusion (show H ≤ χ.ker from inf_le_right)) (Subgroup.inclusion_injective _)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hH
  have hc : ¬ℓ ∣ Nat.card H := hℓ.out.coprime_iff_not_dvd.mp (by
    rw [hk]
    exact ((Nat.coprime_primes hℓ.out hp.out).mpr hne).pow_right k)
  let f : Equiv.Perm H :=
    { toFun x := ⟨a * x.val * b⁻¹, R.mul_mem (R.mul_mem ha x.property.1) (R.inv_mem hb),
        by
          have hx : χ x.val = 1 := x.property.2
          change χ (a * x.val * b⁻¹) = 1
          rw [map_mul, map_mul, map_inv, hx, he, mul_one, mul_inv_cancel]⟩
      invFun x := ⟨a⁻¹ * x.val * b, R.mul_mem (R.mul_mem (R.inv_mem ha) x.property.1) hb,
        by
          have hx : χ x.val = 1 := x.property.2
          change χ (a⁻¹ * x.val * b) = 1
          rw [map_mul, map_mul, map_inv, hx, he, mul_one, inv_mul_cancel]⟩
      left_inv x := Subtype.ext (show a⁻¹ * (a * x.val * b⁻¹) * b = x.val by group)
      right_inv x := Subtype.ext (show a * (a⁻¹ * x.val * b) * b⁻¹ = x.val by group) }
  have hpow (m : ℕ) (x : H) : ((f ^ m) x).val = a ^ m * x.val * (b ^ m)⁻¹ := by
    induction m with
    | zero => simp only [pow_zero, Equiv.Perm.one_apply, one_mul, inv_one, mul_one]
    | succ m ih =>
      rw [pow_succ' f, Equiv.Perm.mul_apply]
      change a * ((f ^ m) x).val * b⁻¹ = _
      rw [ih, pow_succ' a, pow_succ' b, mul_inv_rev]
      simp only [mul_assoc]
  have h : f ^ ℓ ^ n = 1 := by
    ext x
    rw [hpow, ha', hb', inv_one, one_mul, mul_one]
    rfl
  obtain ⟨x, hx⟩ := fixed_point f h hc
  have hv : a * x.val * b⁻¹ = x.val := congrArg Subtype.val hx
  exact ⟨x.val, x.property.1, x.property.2, mul_inv_eq_iff_eq_mul.mpr
    (mul_inv_eq_iff_eq_mul.mp hv).symm⟩

end Nyll.NeukirchUchida.Positive
