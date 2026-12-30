/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Specialization
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Norm.Basic

/-!
# Specializing the norm of a difference over a rational function field

The parameter in the characteristic polynomial and the rational function variable
can be specialized to the same value outside finitely many exceptional points.
-/

@[expose] public section

namespace Nyll.NeukirchUchida

open Filter Polynomial

variable {k F : Type*} [Field k] [Field F]

private theorem eventually_eval_diagonal (p : Polynomial (RatFunc k)) :
    ∀ᶠ c : k in cofinite, (p.eval (RatFunc.C c)).denom.eval c ≠ 0 ∧
      RatFunc.eval (RingHom.id k) c (p.eval (RatFunc.C c)) =
        RatFunc.eval (RingHom.id k) c (p.eval RatFunc.X) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simpa only [eval_C, and_true] using eventually_eval_ne_zero_cofinite a.denom_ne_zero
  | add p q hp hq =>
    filter_upwards [hp, hq, eventually_eval_ne_zero_cofinite (p.eval RatFunc.X).denom_ne_zero,
      eventually_eval_ne_zero_cofinite (q.eval RatFunc.X).denom_ne_zero] with c h₁ h₂ h₃ h₄
    simp only [eval_add]
    constructor
    · intro he
      have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd _ _) he
      rw [eval_mul] at this
      exact mul_ne_zero h₁.1 h₂.1 this
    · rw [RatFunc.eval_add _ _ h₁.1 h₂.1, RatFunc.eval_add _ _ h₃ h₄, h₁.2, h₂.2]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    filter_upwards [ih, eventually_eval_ne_zero_cofinite
      ((C a * X ^ n).eval RatFunc.X).denom_ne_zero] with c h₁ h₂
    simp only [eval_mul (q := X), eval_X]
    constructor
    · intro he
      have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd _ _) he
      exact h₁.1 (by simpa using this)
    · rw [RatFunc.eval_mul _ _ (y := RatFunc.C c) h₁.1 (by simp only [RatFunc.denom_C,
      eval₂_one, ne_eq, one_ne_zero, not_false_eq_true]),
        RatFunc.eval_mul _ _ (y := RatFunc.X) h₂ (by simp only [RatFunc.denom_X, eval₂_one,
          ne_eq, one_ne_zero, not_false_eq_true]),
        h₁.2, RatFunc.eval_C, RatFunc.eval_X, RingHom.id_apply]

/-- If `y` differs from the rational function variable in a finite extension of
`k(X)`, then `Norm(y - c)` is defined and nonzero at `X = c` for all but finitely
many `c`. No separability assumption is needed. -/
theorem eventually_norm_sub_eval_ne_zero [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] {y : F}
    (hy : y ≠ algebraMap (RatFunc k) F RatFunc.X) :
    ∀ᶠ c : k in cofinite, RatFunc.eval (RingHom.id k) c
      (Algebra.norm (RatFunc k) (y - algebraMap (RatFunc k) F (RatFunc.C c))) ≠ 0 := by
  let p := C (Algebra.norm (RatFunc k) (-1 : F)) * (Algebra.lmul (RatFunc k) F y).charpoly
  have hp (t : RatFunc k) :
      p.eval t = Algebra.norm (RatFunc k) (y - algebraMap (RatFunc k) F t) := by
    rw [show y - algebraMap (RatFunc k) F t = -1 * (algebraMap (RatFunc k) F t - y) by
      rw [neg_one_mul, neg_sub], map_mul, Algebra.norm_apply _ (_ - _), map_sub,
      AlgHom.commutes]
    simp only [p, eval_mul, eval_C, LinearMap.eval_charpoly]
  have hn : p.eval RatFunc.X ≠ 0 := (hp _).symm ▸
    Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
  filter_upwards [eventually_eval_diagonal p, eventually_ratFunc_eval_ne_zero hn] with c h hc
  rwa [← hp, h.2]

end Nyll.NeukirchUchida
