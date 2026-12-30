/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Orders at rational points

At a point where a rational function evaluates to a nonzero value, any
factorization as an n-th power times a power of the parameter forces
the latter exponent to be divisible by n.
-/

public section

namespace Nyll.NeukirchUchida

open Polynomial

variable {k : Type*} [Field k]

private lemma order_pow (c : k) {p : k[X]} (hp : p ≠ 0) (n : ℕ) :
    rootMultiplicity c (p ^ n) = n * rootMultiplicity c p := by
  classical
  simp only [rootMultiplicity_eq_multiplicity, ite_eq_right (pow_ne_zero n hp),
    ite_eq_right hp,
    multiplicity_pow (prime_X_sub_C c)]

/-- A local obstruction to being a power modulo a power of a parameter. -/
theorem dvd_of_eval_ne_zero {c : k} {r z : RatFunc k} {n d : ℕ} [NeZero n]
    (hr : RatFunc.eval (RingHom.id k) c r ≠ 0)
    (he : r = z ^ n * (RatFunc.X - RatFunc.C c) ^ d) : n ∣ d := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp only [he, zero_pow (NeZero.ne n), zero_mul, RatFunc.eval_zero, ne_eq,
      not_true_eq_false] at hr
  simp only [RatFunc.eval, eval₂_id, ne_eq, div_eq_zero_iff, not_or] at hr
  have h : r.num * z.denom ^ n = z.num ^ n * (X - C c) ^ d * r.denom := by
    apply RatFunc.algebraMap_injective k
    simp only [map_mul, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [← RatFunc.num_div_denom r, ← RatFunc.num_div_denom z, div_pow, div_mul_eq_mul_div] at he
    exact (div_eq_div_iff (by simpa using r.denom_ne_zero)
      (pow_ne_zero _ (by simpa using z.denom_ne_zero))).mp he
  have hn : r.num ≠ 0 := fun h0 ↦ hr.1 (by rw [h0, eval_zero])
  have hleft := mul_ne_zero hn (pow_ne_zero n z.denom_ne_zero)
  have hright := h ▸ hleft
  have heq := congrArg (rootMultiplicity c) h
  rw [rootMultiplicity_mul hleft, rootMultiplicity_mul hright,
    rootMultiplicity_mul (left_ne_zero_of_mul hright), rootMultiplicity_eq_zero hr.1,
    rootMultiplicity_eq_zero hr.2, rootMultiplicity_X_sub_C_pow,
    order_pow c z.denom_ne_zero, order_pow c (RatFunc.num_ne_zero hz), zero_add, add_zero] at heq
  exact (Nat.dvd_add_right (dvd_mul_right n _)).mp (heq ▸ dvd_mul_right n _)

end Nyll.NeukirchUchida
