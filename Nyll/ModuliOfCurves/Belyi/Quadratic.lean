/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Extension

/-!
# Recovering a marked point from a quadratic map

The map x ↦ x² + s has a unique finite branch value s. A lift through
this map must respect that value, even when the lift on the upper curve
has not been chosen to preserve its coordinate.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open Polynomial

variable {K : Type*} [Field K]

/-- The quadratic map branched at s and infinity. -/
def quadratic (s : K) : K[X] := X ^ 2 + C s

theorem eval_quadratic_zero (s : K) : (quadratic s).eval 0 = s := by
  rw [quadratic, eval_add, eval_pow, eval_X, zero_pow (by decide : 2 ≠ 0), zero_add, eval_C]

theorem derivative_quadratic (s : K) :
    (quadratic s).derivative = C (2 : K) * X := by
  rw [quadratic, derivative_add, derivative_X_pow, derivative_C, add_zero, Nat.cast_ofNat,
    show 2 - 1 = 1 from rfl, pow_one]

variable [CharZero K]

theorem quadratic_marked {s : K} {S : Set K} (hs : s ∈ S) :
    MapsWithCriticalValues (quadratic s) ∅ S := by
  refine ⟨by rw [quadratic, natDegree_X_pow_add_C]; decide, fun x hx => ?_⟩
  have he := hx.resolve_left (Set.notMem_empty x)
  rw [derivative_quadratic, eval_mul, eval_C, eval_X, mul_eq_zero] at he
  rw [he.resolve_left two_ne_zero, eval_quadratic_zero]
  exact hs

private theorem eval_derivative_ne_zero {v : K[X]} (hv : v.natDegree = 1) :
    v.derivative.eval 0 ≠ 0 := by
  have hd := natDegree_derivative_le v
  rw [hv, Nat.sub_self] at hd
  have he := eq_C_of_natDegree_le_zero hd
  intro h
  rw [he, eval_C] at h
  exact derivative_ne_zero.mpr (by rw [hv]; decide : v.natDegree ≠ 0)
    (he.trans (by rw [h, map_zero]))

theorem eval_of_quadratic_lift {u v : K[X]} {s t : K} (hv : v.natDegree = 1)
    (h : u.comp (quadratic s) = v ^ 2 + C t) : u.eval s = t := by
  have hd := congrArg (fun f : K[X] => f.derivative.eval 0) h
  change (u.comp (quadratic s)).derivative.eval 0 =
    (v ^ 2 + C t).derivative.eval 0 at hd
  rw [derivative_comp, derivative_quadratic, eval_mul, eval_mul, eval_X, mul_zero, zero_mul,
    derivative_add, derivative_C, add_zero, derivative_pow, Nat.cast_ofNat,
    show 2 - 1 = 1 from rfl, pow_one, eval_mul, eval_mul, eval_C] at hd
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right
    (eval_derivative_ne_zero hv))).resolve_left two_ne_zero
  have he := congrArg (eval 0) h
  rwa [eval_comp, eval_quadratic_zero, eval_add, eval_pow, hz,
    zero_pow (by decide : 2 ≠ 0), zero_add, eval_C] at he

omit [CharZero K] in
theorem eq_X_of_fixes_zero_one {u : K[X]} (hu : u.natDegree = 1)
    (hz : u.eval 0 = 0) (ho : u.eval 1 = 1) : u = X := by
  have he := eq_X_add_C_of_natDegree_le_one hu.le
  rw [he, eval_add, eval_mul, eval_X, mul_zero, zero_add, eval_C] at hz
  rw [hz, map_zero, add_zero] at he
  rw [he, eval_mul, eval_X, mul_one, eval_C] at ho
  rw [ho, map_one, one_mul] at he
  exact he

end Nyll.ModuliOfCurves.Belyi
