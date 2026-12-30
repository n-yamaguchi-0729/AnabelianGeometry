/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.ProP

/-! # Eigenvectors for a periodic element of an algebraic extension -/

public section

namespace Nyll.NeukirchUchida.Positive

open Finset

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {τ : Gal(A/K)}
    {n : ℕ} {ζ : A}

private theorem shifted {w : A} (hw : w ^ n = 1) (ht : τ w = w)
    {z : A} (hz : (τ ^ n) z = z) :
    w * τ (∑ j ∈ range n, w ^ j * (τ ^ j) z) =
      ∑ j ∈ range n, w ^ j * (τ ^ j) z := by
  let f (j : ℕ) := w ^ j * (τ ^ j) z
  have he : f n = f 0 := by simp only [f, hw, hz, pow_zero, AlgEquiv.one_apply]
  have e := (sum_range_succ' f n).symm.trans (sum_range_succ f n)
  rw [he] at e
  rw [map_sum, mul_sum]
  refine Eq.trans ?_ (add_right_cancel e)
  apply sum_congr rfl
  intro j _
  simp only [f, map_mul, map_pow, ht, pow_succ', AlgEquiv.mul_apply, mul_assoc]

private theorem column (hζ : IsPrimitiveRoot ζ n) {j : ℕ} (hj : j < n) :
    ∑ i ∈ range n, (ζ ^ i) ^ j = if j = 0 then (n : A) else 0 := by
  split
  next h => simp only [h, pow_zero, sum_const, card_range, nsmul_eq_mul, mul_one]
  next h =>
    simp_rw [pow_right_comm ζ _ j]
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt h hj))
    rw [geom_sum_mul, ← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_mul]

/-- Split a periodic element into eigenvectors, with at most one term
for each root of unity. No separability assumption on the base is needed. -/
theorem cyclic_resolution (hζ : IsPrimitiveRoot ζ n) (hn : (n : A) ≠ 0)
    (ht : τ ζ = ζ) {z : A} (hz : (τ ^ n) z = z) :
    ∃ v : ℕ → A, (∑ i ∈ range n, v i) = z ∧ ∀ i, ζ ^ i * τ (v i) = v i := by
  let V (i j : ℕ) := (ζ ^ i) ^ j * (τ ^ j) z
  refine ⟨fun i ↦ (∑ j ∈ range n, V i j) / (n : A), ?_, fun i ↦ ?_⟩
  · simp only [div_eq_mul_inv]
    rw [← sum_mul, ← div_eq_mul_inv, sum_comm, div_eq_iff hn]
    have H (j : ℕ) (hj : j ∈ range n) :
        (∑ i ∈ range n, V i j) = (if j = 0 then (n : A) else 0) * (τ ^ j) z := by
      unfold V
      rw [← sum_mul, column hζ (mem_range.mp hj)]
    have hn' : 0 < n := Nat.pos_of_ne_zero (fun e ↦ hn (by rw [e, Nat.cast_zero]))
    rw [sum_congr rfl H]
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_range, hn', ite_true, pow_zero,
      AlgEquiv.one_apply, mul_comm]
  · rw [map_div₀, map_natCast, ← mul_div_assoc]
    exact congrArg (· / (n : A)) (shifted
      (by rw [pow_right_comm, hζ.pow_eq_one, one_pow] : (ζ ^ i) ^ n = 1)
      (by rw [map_pow, ht]) hz)

end Nyll.NeukirchUchida.Positive
