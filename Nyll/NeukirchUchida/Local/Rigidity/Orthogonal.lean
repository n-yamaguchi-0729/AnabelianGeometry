/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.Estimates

/-! # A power basis with distinct valuation classes -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IsUltrametricDist

variable {A : Type*} [NontriviallyNormedField A] [IsUltrametricDist A]

open Polynomial IntermediateField

variable {E : Type*} [Field E] [Algebra E A] {z : A} {q : ℕ}

/-- The first powers of a root of an Eisenstein polynomial have distinct
values modulo the value group of the coefficient field. -/
structure PowerGap (E : Type*) [Field E] [Algebra E A] (z : A) (q : ℕ) : Prop where
  /-- The generator is nonzero. -/
  pos : 0 < ‖z‖
  /-- Its norm is strictly less than one. -/
  small : ‖z‖ < 1
  /-- The coefficient field has no value strictly between the given power and one. -/
  gap : ∀ x : E, ‖algebraMap E A x‖ < 1 → ‖algebraMap E A x‖ ≤ ‖z‖ ^ q

namespace PowerGap

omit [IsUltrametricDist A] in
private theorem impossible (h : PowerGap E z q) (a b : E) {i j : ℕ}
    (hij : i < j) (hj : j < q) (h₀ : algebraMap E A b * z ^ j ≠ 0)
    (he : ‖algebraMap E A a * z ^ i‖ = ‖algebraMap E A b * z ^ j‖) : False := by
  have hb := norm_ne_zero_iff.mpr (left_ne_zero_of_mul h₀)
  have hi := (pow_pos h.pos i).ne'
  have hx : ‖algebraMap E A (a / b)‖ = ‖z‖ ^ (j - i) := by
    rw [map_div₀, norm_div, div_eq_iff hb]
    apply mul_right_cancel₀ hi
    rw [norm_mul, norm_mul, norm_pow, norm_pow] at he
    rw [he, mul_comm _ ‖algebraMap E A b‖, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hij.le]
  have hlt : ‖algebraMap E A (a / b)‖ < 1 := by
    rw [hx]
    exact pow_lt_one₀ h.pos.le h.small (by omega)
  have he' := h.gap _ hlt
  rw [hx] at he'
  exact (pow_lt_pow_right_of_lt_one₀ h.pos h.small (show j - i < q by omega)).not_ge he'

/-- Each term in a linear combination is at most as large as its sum. -/
theorem term_le (h : PowerGap E z q) (a : ℕ → E) (i : ℕ) (hi : i < q) :
    ‖algebraMap E A (a i) * z ^ i‖ ≤
      ‖∑ j ∈ Finset.range q, algebraMap E A (a j) * z ^ j‖ := by
  refine term_le_sum (Finset.range q) (fun j ↦ algebraMap E A (a j) * z ^ j)
    ?_ i (Finset.mem_range.mpr hi)
  intro j hj k hk hj₀ he
  rcases lt_trichotomy j k with h' | h' | h'
  · have hk₀ := norm_ne_zero_iff.mp (he.symm.trans_ne (norm_ne_zero_iff.mpr hj₀))
    exact (h.impossible (a j) (a k) h' (Finset.mem_range.mp hk) hk₀ he).elim
  · exact h'
  exact (h.impossible (a k) (a j) h' (Finset.mem_range.mp hj) hj₀ he.symm).elim

/-- The degree condition forces a monic polynomial vanishing at the
chosen root to be its minimal polynomial. -/
theorem minpoly_eq (h : PowerGap E z q) (P : E[X]) (hm : P.Monic)
    (hd : P.natDegree = q) (hz : aeval z P = 0) : P = minpoly E z := by
  apply minpoly.unique E z hm hz
  intro Q hQ hq
  rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hQ.ne_zero, hd]
  apply Nat.cast_le.mpr
  by_contra! hn
  have ht := h.term_le Q.coeff Q.natDegree hn
  rw [aeval_eq_sum_range' hn] at hq
  simp only [Algebra.smul_def] at hq
  rw [hq, norm_zero, hQ.coeff_natDegree, map_one, one_mul, norm_pow] at ht
  exact (pow_pos h.pos _).not_ge ht

end PowerGap

end Nyll.NeukirchUchida.Local.Rigidity
