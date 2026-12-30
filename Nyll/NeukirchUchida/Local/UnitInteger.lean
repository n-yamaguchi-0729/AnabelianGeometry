/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.UnitDepth
public import Mathlib.Tactic.Ring

/-! # The power maps on units detect the valuation of every integer -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField WithZero
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]

private theorem nat_le_one (v : Valuation K ℤᵐ⁰) (n : ℕ) : v n ≤ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero, map_zero]; exact zero_le
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (map_one _).le)

private theorem power_error (v : Valuation K ℤᵐ⁰) {x : K} (hx : v x = 1) (n : ℕ) :
    v (x ^ n - 1 - n * (x - 1)) ≤ v (x - 1) ^ 2 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero, sub_self, sub_zero, map_zero]
    exact zero_le
  | succ n ih =>
    have h : x ^ (n + 1) - 1 - ((n + 1 : ℕ) : K) * (x - 1) =
        (x ^ n - 1 - n * (x - 1)) * x + n * (x - 1) ^ 2 := by
      rw [Nat.cast_succ, pow_succ]
      ring
    rw [h]
    apply (v.map_add _ _).trans
    rw [map_mul, hx, mul_one, map_mul, map_pow]
    exact max_le ih ((mul_le_mul_of_nonneg_right (nat_le_one v n) zero_le).trans
      (one_mul _).le)

private theorem power_bound (v : Valuation K ℤᵐ⁰) {x : K} (hx : v x = 1) (n : ℕ) :
    v (x ^ n - 1) ≤ max (v (x - 1)) (v n) * v (x - 1) := by
  have h := v.map_add (x ^ n - 1 - n * (x - 1)) (n * (x - 1))
  rw [sub_add_cancel, map_mul] at h
  apply h.trans
  refine max_le ((power_error v hx n).trans ?_)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le

private theorem power_exact (v : Valuation K ℤᵐ⁰) {x : K} (hx : v x = 1) (n : ℕ)
    (h₀ : v (x - 1) ≠ 0) (h : v (x - 1) < v n) :
    v (x ^ n - 1) = v n * v (x - 1) := by
  have he : v (x ^ n - 1 - n * (x - 1)) < v (n * (x - 1)) := by
    rw [map_mul]
    exact (power_error v hx n).trans_lt (by
      rw [sq]; exact mul_lt_mul_of_pos_right h (pos_of_ne_zero h₀))
  have ht := v.map_add_eq_of_lt_right he
  rwa [sub_add_cancel, map_mul] at ht

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

private theorem nat_value_le (f : 𝒪[K]ˣ ≃* 𝒪[L]ˣ)
    (hf : ∀ (n : ℕ) (x : 𝒪[K]ˣ), x ∈ principalUnits K n ↔ f x ∈ principalUnits L n)
    (n : ℕ) : localIntegerValuation K n ≤ localIntegerValuation L n := by
  let v := localIntegerValuation K
  let w := localIntegerValuation L
  by_contra! h
  change w n < v n at h
  have hn := (zero_le.trans_lt h).ne'
  obtain ⟨t, ht⟩ := localIntegerValuation_surjective K (exp (log (v n) - 1))
  change v t = _ at ht
  have ht' : v t < v n := by
    rw [ht, ← log_lt_log exp_ne_zero hn, log_exp]
    exact sub_one_lt _
  have hu : v (1 + t) = 1 := by
    have h₁ : v t < v 1 := by rw [map_one]; exact ht'.trans_le (nat_le_one v n)
    exact (v.map_add_eq_of_lt_left h₁).trans (map_one _)
  obtain ⟨x, hx⟩ := lift_unit (v.ne_zero_iff.mp (hu.trans_ne one_ne_zero)) hu
  have hx' : ((x : 𝒪[K]) : K) - 1 = t := by
    rw [← integerUnitsToFieldUnits_apply, hx, Units.val_mk0, add_sub_cancel_left]
  have ha := power_exact v (unit_value x) n (by rw [hx', ht]; exact exp_ne_zero)
    (by rw [hx']; exact ht')
  have hb := power_bound w (unit_value (f x)) n
  have hc := displacement_eq f hf (x ^ n)
  rw [map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at hc
  change w (((f x : 𝒪[L]) : L) ^ n - 1) = v (((x : 𝒪[K]) : K) ^ n - 1) at hc
  have hd := displacement_eq f hf x
  rw [hx'] at ha hd
  rw [hc, hd, ha] at hb
  exact hb.not_gt (mul_lt_mul_of_pos_right (max_lt ht' h) (by rw [ht]; exact exp_pos))

/-- The valuation of each natural number is recovered from the groups of
units and their principal-unit filtrations, by measuring the displacement
of n-th powers at arbitrarily deep units. -/
theorem integer_value_eq (f : 𝒪[K]ˣ ≃* 𝒪[L]ˣ)
    (hf : ∀ (n : ℕ) (x : 𝒪[K]ˣ), x ∈ principalUnits K n ↔ f x ∈ principalUnits L n)
    (n : ℕ) : localIntegerValuation K n = localIntegerValuation L n := by
  apply le_antisymm (nat_value_le f hf n)
  exact nat_value_le f.symm (fun m y ↦ by rw [hf, f.apply_symm_apply]) n

end Nyll.NeukirchUchida.Local
