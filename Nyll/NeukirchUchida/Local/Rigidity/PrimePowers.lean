/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.Estimates
public import Mathlib.Algebra.CharP.Lemmas

/-! # Approximate additivity of prime powers -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IsUltrametricDist

variable {A : Type*} [NontriviallyNormedField A] [IsUltrametricDist A]

variable {p : ℕ}

/-- The binomial error is bounded by the norm of the residue prime.
This also gives exact additivity when that prime vanishes. -/
theorem prime_power_error (hp : p.Prime) {x y : A} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖(x + y) ^ (p ^ n) - (x ^ (p ^ n) + y ^ (p ^ n))‖ ≤ ‖(p : A)‖ := by
  rw [add_pow_prime_pow_eq' hp, add_sub_cancel_left, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  apply error_mul
  · apply error_mul
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy
  simpa only [nsmul_eq_mul, mul_one, norm_one] using
    norm_nsmul_le (1 : A) ((p ^ n).choose i / p)

/-- A linear combination of the three powers used for translation. -/
def linearized (p : ℕ) (b c x : A) : A := x ^ (p ^ 2) - b * x ^ p + c * x

/-- Translation by a zero of the linearized expression introduces
an error bounded uniformly by the residue prime. -/
theorem linearized_error (hp : p.Prime) {b c x y : A}
    (hb : ‖b‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hz : linearized p b c y = 0) :
    ‖linearized p b c (x + y) - linearized p b c x‖ ≤ ‖(p : A)‖ := by
  have ht := prime_power_error hp hx hy 1
  rw [pow_one] at ht
  have hh := error_sub (prime_power_error hp hx hy 2) (error_mul hb ht)
  rw [← sub_zero (linearized p b c (x + y) - _), ← hz]
  refine le_trans (le_of_eq (congrArg norm ?_)) hh
  unfold linearized
  ring

end Nyll.NeukirchUchida.Local.Rigidity
