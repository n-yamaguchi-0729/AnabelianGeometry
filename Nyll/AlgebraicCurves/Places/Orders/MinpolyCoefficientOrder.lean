/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push

/-! # Coefficients detecting nonzero order

If all nonzero coefficients have valuation one, a root of valuation
different from one forces either the leading term or the constant term
to dominate strictly. Neither is possible in a vanishing sum.
-/

@[expose] public section

namespace AlgebraicCurve.Place

open Polynomial

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F'] [Algebra F F']
  [FiniteDimensional F F'] (w : Place K F')

private theorem no_dominant_term {s : Finset ℕ} {a : ℕ → F'} (zero : ∑ i ∈ s, a i = 0)
    {i : ℕ} (mem : i ∈ s) (nz : w.adicValuation (a i) ≠ 0)
    (large : ∀ j ∈ s.erase i, w.adicValuation (a j) < w.adicValuation (a i)) : False := by
  have value := w.adicValuation.map_sum_eq_of_lt (f := a) mem (fun j hj => by
    obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp hj
    exact large j (Finset.mem_erase.mpr ⟨fun eq => outside (Finset.mem_singleton.mpr eq), inside⟩))
  rw [zero, map_zero] at value
  exact nz value.symm

/-- A nonzero element with nonzero order has a nonleading nonzero minimal-polynomial
coefficient whose image has nonzero order at the same place. -/
theorem exists_minpoly_coeff_ord_ne_zero {f : F'} (hf : f ≠ 0) (hford : w.ord f ≠ 0) :
    ∃ i < (minpoly F f).natDegree, (minpoly F f).coeff i ≠ 0 ∧
      w.ord (algebraMap F F' ((minpoly F f).coeff i)) ≠ 0 := by
  by_contra none
  let P := minpoly F f
  let a (i : ℕ) := algebraMap F F' (P.coeff i) * f ^ i
  have integral : IsIntegral F f := Algebra.IsIntegral.isIntegral f
  have monic : P.Monic := minpoly.monic integral
  have root : ∑ i ∈ Finset.range (P.natDegree + 1), a i = 0 := by
    have eq := minpoly.aeval F f
    rw [aeval_def, eval₂_eq_sum_range] at eq
    exact eq
  have weight (i : ℕ) (le : i ≤ P.natDegree) (nz : P.coeff i ≠ 0) :
      w.adicValuation (a i) = w.adicValuation f ^ i := by
    have unit : w.ord (algebraMap F F' (P.coeff i)) = 0 := by
      rcases le.eq_or_lt with rfl | lt
      · rw [monic.coeff_natDegree, map_one, w.ord_one]
      · exact Classical.byContradiction fun bad => none ⟨i, lt, nz, bad⟩
    unfold a
    rw [map_mul, map_pow, w.adicValuation_eq_exp_neg_ord ((map_ne_zero (algebraMap F F')).mpr nz),
      unit, neg_zero, WithZero.exp_zero, one_mul]
  have bound (i : ℕ) (le : i ≤ P.natDegree) :
      w.adicValuation (a i) ≤ w.adicValuation f ^ i := by
    rcases eq_or_ne (P.coeff i) 0 with zero | nz
    · unfold a
      rw [zero, map_zero, zero_mul, map_zero]
      exact zero_le
    · exact (weight i le nz).le
  rcases lt_trichotomy (w.adicValuation f) 1 with small | unit | large
  · have first := weight 0 (Nat.zero_le _) (minpoly.coeff_zero_ne_zero integral hf)
    rw [pow_zero] at first
    refine w.no_dominant_term root (Finset.mem_range.mpr (Nat.succ_pos _))
      (first.trans_ne one_ne_zero) ?_
    intro j hj
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hj
    rw [first]
    exact (bound j (Nat.le_of_lt_succ (Finset.mem_range.mp mem))).trans_lt
      (pow_lt_one₀ zero_le small ne)
  · apply hford
    rw [Place.ord, unit, WithZero.log_one, neg_zero]
  · have last := weight P.natDegree le_rfl (monic.coeff_natDegree.trans_ne one_ne_zero)
    refine w.no_dominant_term root (Finset.mem_range.mpr (Nat.lt_succ_self _))
      (last.trans_ne (pow_ne_zero _ (w.adicValuation_ne_zero hf))) ?_
    intro j hj
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hj
    have le := Nat.le_of_lt_succ (Finset.mem_range.mp mem)
    rw [last]
    exact (bound j le).trans_lt (pow_lt_pow_right₀ large (lt_of_le_of_ne le ne))

end AlgebraicCurve.Place
