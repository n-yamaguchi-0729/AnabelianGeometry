/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.PrimePowers
public import Mathlib.Tactic.LinearCombination

/-! # Two prescribed directions for the translation test -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IsUltrametricDist

variable {A : Type*} [NontriviallyNormedField A] [IsUltrametricDist A]

variable {E : Type*} [Field E] [Algebra E A] {z : A} {q : ℕ}

variable {p : ℕ}

/-- The slope of the Frobenius secant is integral. When the two points
coincide one may take slope one, keeping the polynomial separable. -/
theorem exists_slope (hp : p.Prime) (a : E) (ha : ‖algebraMap E A a‖ ≤ 1) :
    ∃ v : E, ‖algebraMap E A v‖ ≤ 1 ∧ ((p : E) = 0 → v ≠ 0) ∧
      a ^ (p ^ 2) - a ^ p = v * (a ^ p - a) := by
  rw [pow_two, pow_mul]
  by_cases he : a ^ p = a
  · refine ⟨1, by rw [map_one, norm_one], fun _ ↦ one_ne_zero, ?_⟩
    rw [he, he, sub_self, mul_zero]
  have he' := sub_ne_zero.mpr he
  refine ⟨((a ^ p) ^ p - a ^ p) / (a ^ p - a), ?_, ?_, ?_⟩
  · rw [map_div₀, norm_div]
    apply (div_le_one (norm_pos_iff.mpr ((map_ne_zero _).mpr he'))).mpr
    simp only [map_sub, map_pow]
    exact power_distance (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha) ha p
  · intro hz
    have : CharP E p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
    have : Fact p.Prime := ⟨hp⟩
    exact div_ne_zero (sub_ne_zero.mpr ((frobenius E p).injective.ne he)) he'
  exact (div_mul_cancel₀ _ he').symm

omit [IsUltrametricDist A] in
/-- Vanishing in both prescribed directions uses only the secant equation. -/
theorem direction_zero (hp : p.Prime) (v a δ : A)
    (hv : a ^ (p ^ 2) - a ^ p = v * (a ^ p - a)) :
    linearized p ((1 + v) * δ ^ (p ^ 2 - p)) (v * δ ^ (p ^ 2 - 1)) (a * δ) = 0 := by
  have hq : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
  have he : δ ^ (p ^ 2 - p) * δ ^ p = δ ^ (p ^ 2) := by
    rw [← pow_add, Nat.sub_add_cancel hq]
  have hf : δ ^ (p ^ 2 - 1) * δ = δ ^ (p ^ 2) := by
    rw [← pow_succ, Nat.sub_add_cancel (hp.pos.trans_le hq)]
  unfold linearized
  rw [mul_pow, mul_pow]
  calc
    _ = (a ^ (p ^ 2) - (1 + v) * a ^ p + v * a) * δ ^ (p ^ 2) := by
      linear_combination -((1 + v) * a ^ p) * he + v * a * hf
    _ = 0 := by rw [show a ^ (p ^ 2) - (1 + v) * a ^ p + v * a = 0 by
                    linear_combination hv, zero_mul]

end Nyll.NeukirchUchida.Local.Rigidity
