/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Period
public import Mathlib.RingTheory.Valuation.RamificationGroup

/-! # Separation of the cyclic eigenvectors by a valuation -/

public section

namespace Nyll.NeukirchUchida.Positive

open Finset

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {τ : Gal(A/K)}
    {U : ValuationSubring A} {ℓ n : ℕ}

private theorem descend (h : ∀ z : A, U.valuation z = 1 → τ (z ^ ℓ) = z ^ ℓ → τ z = z)
    {z : A} (hz : U.valuation z = 1) (he : τ (z ^ ℓ ^ n) = z ^ ℓ ^ n) :
    τ z = z := by
  induction n with
  | zero => simpa only [pow_zero, pow_one] using he
  | succ n ih =>
    rw [pow_succ, pow_mul] at he
    exact ih (h _ (by rw [map_pow, hz, one_pow]) he)

variable {m : ℕ} {ζ : A} {v : ℕ → A}

private theorem fixes_power (hζ : IsPrimitiveRoot ζ m)
    (hv : ∀ i, ζ ^ i * τ (v i) = v i) (i : ℕ) :
    τ (v i ^ m) = v i ^ m := by
  have e := congrArg (· ^ m) (hv i)
  rwa [mul_pow, pow_right_comm ζ, hζ.pow_eq_one, one_pow, one_mul, ← map_pow] at e

private theorem separate (h : ∀ z : A, U.valuation z = 1 → τ (z ^ ℓ) = z ^ ℓ → τ z = z)
    (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) (hv : ∀ i, ζ ^ i * τ (v i) = v i)
    {i j : ℕ} (hi : i < ℓ ^ n) (hj : j < ℓ ^ n) (hj' : v j ≠ 0)
    (he : U.valuation (v i) = U.valuation (v j)) : i = j := by
  have hn := U.valuation.ne_zero_iff.mpr hj'
  have hi' := U.valuation.ne_zero_iff.mp (he.trans_ne hn)
  have hu : U.valuation (v i / v j) = 1 := by rw [map_div₀, he, div_self hn]
  have ht : τ (v i / v j) = v i / v j := descend h (n := n) hu (by
    rw [div_pow, map_div₀, fixes_power hζ hv, fixes_power hζ hv])
  rw [map_div₀, div_eq_div_iff ((map_ne_zero τ).mpr hj') hj'] at ht
  apply hζ.pow_inj hi hj
  apply mul_right_cancel₀ (mul_ne_zero ((map_ne_zero τ).mpr hi') hj')
  rw [← mul_assoc, hv, ht, mul_left_comm, hv]

/-- Distinct nonzero components have distinct values, so cancellation
cannot make a nonintegral component contribute to an integral sum. -/
theorem integral_components (h : ∀ z : A, U.valuation z = 1 → τ (z ^ ℓ) = z ^ ℓ → τ z = z)
    (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) (hv : ∀ i, ζ ^ i * τ (v i) = v i)
    (hs : U.valuation (∑ i ∈ range (ℓ ^ n), v i) ≤ 1) :
    ∀ i ∈ range (ℓ ^ n), U.valuation (v i) ≤ 1 := by
  intro i hi
  by_contra! he
  obtain ⟨j, hj, hmax⟩ := exists_max_image _ (fun a ↦ U.valuation (v a)) ⟨i, hi⟩
  have hj' := he.trans_le (hmax i hi)
  apply hj'.not_ge
  refine Eq.trans_le (U.valuation.map_sum_eq_of_lt hj ?_).symm hs
  intro k hk
  obtain ⟨hk, hne⟩ := mem_sdiff.mp hk
  exact (hmax k hk).lt_of_ne (fun e ↦ hne (mem_singleton.mpr
    (separate h hζ hv (mem_range.mp hk) (mem_range.mp hj)
      (U.valuation.ne_zero_iff.mp (zero_lt_one.trans hj').ne') e)))

/-- The reduction of a sum is unchanged. All its components that
survive reduction are fixed. -/
theorem integral_difference (h : ∀ z : A, U.valuation z = 1 → τ (z ^ ℓ) = z ^ ℓ → τ z = z)
    (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) (hn : ℓ ^ n ≠ 0) (hv : ∀ i, ζ ^ i * τ (v i) = v i)
    (hs : U.valuation (∑ i ∈ range (ℓ ^ n), v i) ≤ 1) :
    U.valuation (τ (∑ i ∈ range (ℓ ^ n), v i) - ∑ i ∈ range (ℓ ^ n), v i) < 1 := by
  rw [map_sum, ← sum_sub_distrib]
  apply U.valuation.map_sum_lt one_ne_zero
  intro i hi
  have hf := fixes_power hζ hv i
  rcases (integral_components h hζ hv hs i hi).eq_or_lt with e | e
  · rw [descend h e hf, sub_self, map_zero]
    exact zero_lt_one
  have he : U.valuation (τ (v i)) = U.valuation (v i) := by
    rw [← pow_left_inj₀ zero_le zero_le hn, ← map_pow, ← map_pow, ← map_pow, hf]
  exact (U.valuation.map_sub_le he.le le_rfl).trans_lt e

end Nyll.NeukirchUchida.Positive
