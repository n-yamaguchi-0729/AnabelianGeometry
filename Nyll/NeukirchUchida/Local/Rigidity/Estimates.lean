/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.Powers

/-! # Ultrametric estimates for first differences -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IsUltrametricDist

variable {A : Type*} [NontriviallyNormedField A] [IsUltrametricDist A]

/-- A strictly smaller perturbation does not change the norm. -/
theorem norm_perturb {x y : A} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have ht := norm_add_eq_max_of_norm_ne_norm (x := x - y) (y := y) h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at ht

/-- Even if several terms vanish, the norm dominates every term when
nonzero summands have distinct norms. -/
theorem term_le_sum {ι : Type*} (s : Finset ι) (f : ι → A)
    (h : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → ‖f i‖ = ‖f j‖ → i = j)
    (i : ι) (hi : i ∈ s) : ‖f i‖ ≤ ‖∑ j ∈ s, f j‖ := by
  classical
  by_cases hi₀ : f i = 0
  · rw [hi₀, norm_zero]
    exact norm_nonneg _
  let t := s.filter (fun j ↦ f j ≠ 0)
  have hi' : i ∈ t := Finset.mem_filter.mpr ⟨hi, hi₀⟩
  have hd : (t : Set ι).Pairwise fun i j ↦ ‖f i‖ ≠ ‖f j‖ := by
    intro a ha b hb hab he
    obtain ⟨ha, ha₀⟩ := Finset.mem_filter.mp ha
    exact hab (h a ha b (Finset.mem_filter.mp hb).1 ha₀ he)
  rw [← Finset.sum_filter_ne_zero s, norm_sum_eq_sup'_of_pairwise_ne ⟨i, hi'⟩ hd]
  exact Finset.le_sup' (fun i ↦ ‖f i‖) hi'

/-- Raising to a natural power is nonexpanding on the unit ball. -/
theorem power_distance {x y : A} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self, norm_zero]; exact norm_nonneg _
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) =
      x * (x ^ n - y ^ n) + y ^ n * (x - y) by ring]
    exact error_add (error_mul hx ih)
      (error_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy) le_rfl)

/-- A relative bound on a small translation persists on all powers. -/
theorem power_displacement {z x : A} {r : ℝ}
    (hr : 0 ≤ r) (hx : ‖x‖ = ‖z‖) (h : ‖x - z‖ ≤ r * ‖z‖)
    (n : ℕ) : ‖x ^ n - z ^ n‖ ≤ r * ‖z ^ n‖ := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, sub_self, norm_zero, norm_one, mul_one]
    exact hr
  | succ n ih =>
    rw [show x ^ (n + 1) - z ^ (n + 1) =
      x * (x ^ n - z ^ n) + z ^ n * (x - z) by ring]
    apply error_add
    · rw [norm_mul, hx, pow_succ, norm_mul, mul_comm _ ‖z‖, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
    rw [norm_mul, pow_succ, norm_mul, mul_left_comm r]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- If two translations are proportional to first order, they act
proportionally on each power with a uniform relative error. -/
theorem power_error {z x y a : A} {ρ r : ℝ} (ha : ‖a‖ ≤ 1)
    (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hx : ‖x‖ = ‖z‖) (hy : ‖y‖ = ‖z‖)
    (hd : ‖x - z‖ ≤ r * ‖z‖) (he : ‖y - x‖ ≤ ρ * ‖z‖)
    (hf : ‖y - z - a * (x - z)‖ ≤ ρ * r * ‖z‖) (n : ℕ) :
    ‖y ^ n - z ^ n - a * (x ^ n - z ^ n)‖ ≤ ρ * r * ‖z ^ n‖ := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, sub_self, mul_zero, sub_zero, norm_zero, norm_one, mul_one]
    exact mul_nonneg hρ hr
  | succ n ih =>
    rw [show y ^ (n + 1) - z ^ (n + 1) - a * (x ^ (n + 1) - z ^ (n + 1)) =
      y * (y ^ n - z ^ n - a * (x ^ n - z ^ n)) +
      (y - z - a * (x - z)) * z ^ n + a * ((y - x) * (x ^ n - z ^ n)) by ring,
      pow_succ, norm_mul, mul_comm ‖z ^ n‖, ← mul_assoc (ρ * r)]
    refine error_add (error_add ?_ ?_) (error_mul ha ?_)
    · rw [norm_mul, hy, mul_comm (ρ * r) ‖z‖, mul_assoc ‖z‖]
      exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    rw [norm_mul, mul_assoc ρ r, mul_comm r ‖z‖, ← mul_assoc ρ ‖z‖, mul_assoc (ρ * ‖z‖)]
    exact mul_le_mul he (power_displacement hr hx hd n) (norm_nonneg _)
      (mul_nonneg hρ (norm_nonneg _))

end Nyll.NeukirchUchida.Local.Rigidity
