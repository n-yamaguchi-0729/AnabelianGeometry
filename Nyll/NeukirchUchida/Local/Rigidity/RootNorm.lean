/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.Sparse

/-! # The norm of a root of the translation polynomial -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IsUltrametricDist

variable {A : Type*} [NontriviallyNormedField A] [IsUltrametricDist A]

variable {p : ℕ}

private theorem strict_sub {x y : A} {b : ℝ} (hx : ‖x‖ < b) (hy : ‖y‖ < b) :
    ‖x - y‖ < b := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans_lt (max_lt hx (by rwa [norm_neg]))

/-- Only the leading and constant terms can contribute to the norm at
a root. This also proves integrality of the root. -/
theorem root_norm (hp : p.Prime) {b c z π : A}
    (hπ₀ : 0 < ‖π‖) (hπ : ‖π‖ < 1) (hb : ‖b‖ ≤ ‖π‖) (hc : ‖c‖ ≤ ‖π‖)
    (hz : linearized p b c z = π) : ‖z‖ < 1 ∧ ‖z‖ ^ (p ^ 2) = ‖π‖ := by
  have he : z ^ (p ^ 2) - π = b * z ^ p - c * z := by
    rw [← hz, linearized]
    ring
  have hz₁ : ‖z‖ < 1 := by
    by_contra! hn
    have hx : 1 ≤ ‖z ^ (p ^ 2)‖ := by rw [norm_pow]; exact one_le_pow₀ hn
    have ht : ‖b * z ^ p - c * z‖ < ‖z ^ (p ^ 2)‖ := by
      rw [norm_pow]
      apply strict_sub
      · rw [norm_mul, norm_pow]
        exact (mul_lt_mul_of_pos_right (hb.trans_lt hπ)
          (pow_pos (zero_lt_one.trans_le hn) p)).trans_le (by
            rw [one_mul]
            exact pow_le_pow_right₀ hn (Nat.le_self_pow (by decide) p))
      rw [norm_mul]
      exact (mul_lt_mul_of_pos_right (hc.trans_lt hπ) (zero_lt_one.trans_le hn)).trans_le (by
        rw [one_mul]
        exact le_self_pow₀ hn (pow_ne_zero _ hp.ne_zero))
    have hh := norm_perturb (x := π) (y := z ^ (p ^ 2)) (by rw [norm_sub_rev, he]; exact ht)
    exact (hπ.trans_le hx).ne hh
  refine ⟨hz₁, ?_⟩
  rw [← norm_pow]
  apply norm_perturb
  rw [he]
  apply strict_sub
  · rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg z) _)).trans_lt
      (by
        have hlt := pow_lt_one₀ (norm_nonneg z) hz₁ hp.ne_zero
        simpa only [mul_one] using mul_lt_mul_of_pos_left hlt hπ₀)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg z)).trans_lt
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left hz₁ hπ₀)

/-- Both coefficients have norm at most that of the common scale. -/
theorem coefficient_bounds (hp : p.Prime) {v δ : A} (hv : ‖v‖ ≤ 1) (hδ : ‖δ‖ ≤ 1) :
    ‖(1 + v) * δ ^ (p ^ 2 - p)‖ ≤ ‖δ‖ ∧ ‖v * δ ^ (p ^ 2 - 1)‖ ≤ ‖δ‖ := by
  have hp' : p < p ^ 2 := by
    rw [pow_two]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hp.pos
  have h (i : ℕ) (hi : i < p ^ 2) : ‖δ ^ (p ^ 2 - i)‖ ≤ ‖δ‖ := by
    rw [norm_pow]
    simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg δ)
      hδ (show 1 ≤ p ^ 2 - i by omega)
  exact ⟨error_mul (error_add (norm_one.le) hv) (h p hp'),
    error_mul hv (h 1 (hp.one_lt.trans hp'))⟩

end Nyll.NeukirchUchida.Local.Rigidity
