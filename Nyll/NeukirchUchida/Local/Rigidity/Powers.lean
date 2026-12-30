/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.Commutator
public import Mathlib.Tactic.Ring

/-! # Bounds for commutators with powers -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IntermediateField IsUltrametricDist

variable {K A : Type*} [Field K] [NontriviallyNormedField A] [IsUltrametricDist A]
    [Algebra K A] [IsGalois K A]
    {f : A →+ A} {C ρ θ : ℝ}

/-- Two errors bounded by the same constant can be added without loss. -/
theorem error_add {x y : A} {b : ℝ} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) : ‖x + y‖ ≤ b :=
  (norm_add_le_max x y).trans (max_le hx hy)

/-- Subtraction has the same property. -/
theorem error_sub {x y : A} {b : ℝ} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) : ‖x - y‖ ≤ b := by
  rw [sub_eq_add_neg]
  exact error_add hx (by rwa [norm_neg])

omit [IsUltrametricDist A] in
/-- An integral coefficient cannot magnify an error. -/
theorem error_mul {x y : A} {b : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ b) : ‖x * y‖ ≤ b := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

omit [IsUltrametricDist A] in
private theorem commutator_pow_step (f : A →+ A) (a y : A) (m : ℕ) :
    commutatorMap f (a ^ (m + 1 + 1)) y -
        ((m + 1 + 1 : ℕ) : A) * a ^ (m + 1) * commutatorMap f a y =
      commutatorMap (commutatorMap f a) (a ^ (m + 1)) y +
        a * (commutatorMap f (a ^ (m + 1)) y -
          ((m + 1 : ℕ) : A) * a ^ m * commutatorMap f a y) := by
  have he : a ^ (m + 1 + 1) * y = a * (a ^ (m + 1) * y) := by ring
  simp only [commutatorMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, he, Nat.cast_add, Nat.cast_one]
  ring

/-- For a power, the commutator differs from the formal derivative times
the original commutator by an iterated commutator error. -/
theorem commutator_pow_error (f : A →+ A) (a y : A) (ha : ‖a‖ ≤ 1) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ c : A, ‖c‖ ≤ 1 → ‖commutatorMap (commutatorMap f a) c y‖ ≤ b) (m : ℕ) :
    ‖commutatorMap f (a ^ (m + 1)) y -
      ((m + 1 : ℕ) : A) * a ^ m * commutatorMap f a y‖ ≤ b := by
  induction m with
  | zero =>
    simpa only [zero_add, pow_one, pow_zero, Nat.cast_one, one_mul, sub_self, norm_zero] using hb
  | succ m ih =>
    rw [commutator_pow_step]
    exact error_add (h _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha))
      (error_mul ha ih)

end Nyll.NeukirchUchida.Local.Rigidity
