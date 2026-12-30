/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Polynomial
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# Moving algebraic points and critical values to the rational line

In the quotient by the derivative, take the minimal polynomial of the
class of the original polynomial. It vanishes on every critical value,
and its degree is strictly smaller. This avoids choices of conjugates.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open Polynomial

/-- A polynomial of smaller degree vanishing on all critical values, including
those obtained over an extension of the field of coefficients. -/
theorem criticalValuePolynomial {k : Type*} [Field k] [CharZero k]
    {p : k[X]} (hp : p.natDegree ≠ 0) :
    ∃ q : k[X], q ≠ 0 ∧ q.natDegree < p.natDegree ∧
      ∀ {K : Type*} [Field K] [Algebra k K] (x : K),
        aeval x p.derivative = 0 → aeval (aeval x p) q = 0 := by
  let b := AdjoinRoot.powerBasis (derivative_ne_zero.mpr hp)
  let : Module.Finite k (AdjoinRoot p.derivative) := b.finite
  let v := aeval (AdjoinRoot.root p.derivative) p
  refine ⟨minpoly k v, minpoly.ne_zero (Algebra.IsIntegral.isIntegral v), ?_, ?_⟩
  · exact (minpoly.natDegree_le v).trans_lt
      (b.finrank.trans_lt (natDegree_derivative_lt hp))
  intro K _ _ x hx
  let φ := AdjoinRoot.liftAlgHom p.derivative (Algebra.ofId k K) x
    (show p.derivative.eval₂ (algebraMap k K) x = 0 from hx)
  have he : φ v = aeval x p := by
    dsimp only [v]
    rw [← aeval_algHom_apply]
    exact congrArg (fun y => aeval y p) (AdjoinRoot.liftAlgHom_root ..)
  rw [← he, aeval_algHom_apply, minpoly.aeval, map_zero]

variable (K : Type*) [Field K] [CharZero K]

private theorem rationalize_roots (p : ℚ[X]) (hp : p ≠ 0) :
    ∃ r : ℚ[X], MapsWithCriticalValues (r.map (algebraMap ℚ K))
      {x : K | aeval x p = 0} (Set.range (algebraMap ℚ K)) := by
  by_cases hd : p.natDegree = 0
  · refine ⟨X, ?_⟩
    rw [map_X]
    refine ⟨by rw [natDegree_X]; exact one_ne_zero, fun x h => ?_⟩
    rcases h with hx | hx
    · change aeval x p = 0 at hx
      have hconst := eq_C_of_natDegree_eq_zero hd
      rw [hconst, aeval_C, map_eq_zero] at hx
      exact (hp (hconst.trans (by rw [hx, map_zero]))).elim
    · rw [derivative_X, eval_one] at hx
      exact (one_ne_zero hx).elim
  obtain ⟨q, hq, hdeg, hcrit⟩ := criticalValuePolynomial hd
  obtain ⟨r, hr⟩ := rationalize_roots q hq
  refine ⟨r.comp p, ?_⟩
  rw [map_comp]
  have hr' := hr
  simp only [MapsWithCriticalValues, natDegree_map, derivative_map, eval_map_algebraMap] at hr'
  refine ⟨by rw [natDegree_comp, natDegree_map, natDegree_map]; exact mul_ne_zero hr'.1 hd,
    fun x h => ?_⟩
  rw [eval_comp, eval_map_algebraMap, eval_map_algebraMap]
  rcases h with hx | hx
  · change aeval x p = 0 at hx
    rw [hx, ← map_zero (algebraMap ℚ K), aeval_algebraMap_apply_eq_algebraMap_eval]
    exact Set.mem_range_self _
  rw [derivative_comp, eval_mul, eval_comp, derivative_map, derivative_map,
    eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap, mul_eq_zero] at hx
  exact hr'.2 _ (hx.imp_left (hcrit x))
termination_by p.natDegree

/-- A single rational polynomial sends a finite algebraic set and all its
own critical points to rational values. -/
theorem rationalize [Algebra.IsAlgebraic ℚ K] (s : Set K) (hs : s.Finite) :
    ∃ r : ℚ[X], MapsWithCriticalValues (r.map (algebraMap ℚ K)) s
      (Set.range (algebraMap ℚ K)) := by
  classical
  let p := ∏ x ∈ hs.toFinset, minpoly ℚ x
  have hp : p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ => minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  obtain ⟨r, hr⟩ := rationalize_roots K p hp
  refine ⟨r, hr.mono ?_⟩
  intro x hx
  change aeval x p = 0
  unfold p
  rw [map_prod]
  exact Finset.prod_eq_zero (hs.mem_toFinset.mpr hx) (minpoly.aeval ℚ x)

end Nyll.ModuliOfCurves.Belyi
