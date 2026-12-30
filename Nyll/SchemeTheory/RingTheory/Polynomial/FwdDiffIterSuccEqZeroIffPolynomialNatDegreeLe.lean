/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.Eval.SMul

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Pochhammer
import StacksFrontier.Algebra.Polynomial.Numerical

/-!
# Finite differences and polynomials

First integrate a rational polynomial sequence using Stacks. For sequences on
the integers over any field of characteristic zero, translate the Newton
polynomial once after summing. The polynomials based at two integers agree
on their common upper ray.
-/

@[expose] public section

namespace Polynomial

/-- A rational sequence with polynomial forward difference is represented by a polynomial
whose degree is at most one higher. -/
theorem exists_degree_lt_of_forall_nat_sub_eq (f : ℕ → ℚ) (q : ℚ[X]) (e : ℕ) (hq : q.degree < e)
    (hf : ∀ n : ℕ, f (n + 1) - f n = q.eval (n : ℚ)) :
    ∃ p : ℚ[X], p.degree < (e + 1 : ℕ) ∧ ∀ n : ℕ, f n = p.eval (n : ℚ) := by
  have primitive : ∃ p : ℚ[X], p.natDegree ≤ e ∧ p.eval 0 = 0 ∧
      ∀ x : ℚ, p.eval (x + 1) - p.eval x = q.eval x := by
    by_cases hz : q = 0
    · subst q
      exact ⟨0, by rw [natDegree_zero]; exact Nat.zero_le _, eval_zero,
        fun x => by simp only [eval_zero, sub_zero]⟩
    have bound := (natDegree_lt_iff_degree_lt hz).mpr hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ((Nat.zero_le _).trans_lt bound))
    exact exists_antidifference k q (Nat.le_of_lt_succ bound)
  obtain ⟨p, deg, initial, step⟩ := primitive
  refine ⟨C (f 0) + p, ?_, ?_⟩
  · have hc : (C (f 0)).natDegree ≤ e := by rw [natDegree_C]; exact Nat.zero_le _
    apply lt_of_le_of_lt (degree_le_of_natDegree_le (natDegree_add_le_of_degree_le hc deg))
    exact Nat.cast_lt.mpr (Nat.lt_succ_self e)
  intro n
  rw [eval_add, eval_C]
  induction n with
  | zero => rw [Nat.cast_zero, initial, add_zero]
  | succ n ih =>
    rw [Nat.cast_succ, ← sub_add_cancel (f (n + 1)) (f n), hf, ← step, ih,
      add_left_comm, sub_add_cancel]

end Polynomial

section ProofImplementation

namespace AlgebraicCurves.Foundations.Polynomial.Proofs
namespace fwdDiff_iter_succ_eq_zero_iff_exists_polynomial_natDegree_le

open _root_.Polynomial Finset

namespace P2mNewton

variable {R : Type*} [Field R]

/-- The binomial polynomial obtained by dividing the descending Pochhammer polynomial by the
factorial. -/
noncomputable def binom (k : ℕ) : R[X] := descPochhammer R k * C ((k.factorial : R)⁻¹)

theorem binom_eval_natCast [CharZero R] (k n : ℕ) :
    (binom k : R[X]).eval (n : R) = (n.choose k : R) := by
  rw [Nat.cast_choose_eq_descPochhammer_div R, div_eq_mul_inv, binom, eval_mul, eval_C]

theorem natDegree_binom_le (k : ℕ) : (binom k : R[X]).natDegree ≤ k := by
  exact (natDegree_mul_C_le (descPochhammer R k) _).trans (descPochhammer_natDegree R k).le

/-- The truncated Newton interpolation polynomial formed from forward differences at the base
point. -/
noncomputable def newton (f : ℤ → R) (d : ℕ) (y : ℤ) : R[X] :=
  (∑ k ∈ range (d + 1), (fwdDiff (1 : ℤ))^[k] f y • (binom k : R[X])).comp
    (X - C (y : R))

theorem natDegree_newton_le (f : ℤ → R) (d : ℕ) (y : ℤ) : (newton f d y).natDegree ≤ d := by
  unfold newton
  refine natDegree_comp_le.trans ?_
  rw [natDegree_X_sub_C, mul_one]
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_smul_le _ _).trans
    ((natDegree_binom_le k).trans (Nat.le_of_lt_succ (mem_range.mp hk)))

theorem newton_eval [CharZero R] (f : ℤ → R) (d : ℕ) (y : ℤ) (n : ℕ) :
    (newton f d y).eval ((y + n : ℤ) : R) =
      ∑ k ∈ range (d + 1), (n.choose k : R) * (fwdDiff (1 : ℤ))^[k] f y := by
  rw [newton, eval_comp, eval_sub, eval_X, eval_C, Int.cast_add, Int.cast_natCast,
    add_sub_cancel_left, eval_finsetSum]
  exact sum_congr rfl fun k _ => by rw [eval_smul, binom_eval_natCast, smul_eq_mul, mul_comm]

theorem iter_zero (i : ℕ) : (fwdDiff (1 : ℤ))^[i] (0 : ℤ → R) = 0 := by
  rw [← fwdDiff_aux.coe_fwdDiffₗ_pow]
  exact map_zero _

theorem iter_eq_zero_of_le {f : ℤ → R} {d : ℕ} (h : ∀ n, (fwdDiff (1 : ℤ))^[d + 1] f n = 0)
    {j : ℕ} (hj : d + 1 ≤ j) (n : ℤ) : (fwdDiff (1 : ℤ))^[j] f n = 0 := by
  induction j, hj using Nat.le_induction generalizing n with
  | base => exact h n
  | succ j _ previous =>
    rw [Function.iterate_succ_apply']
    change (fwdDiff (1 : ℤ))^[j] f (n + 1) - (fwdDiff (1 : ℤ))^[j] f n = 0
    rw [previous, previous, sub_zero]

theorem eq_newton_eval [CharZero R] {f : ℤ → R} {d : ℕ}
    (h : ∀ n, (fwdDiff (1 : ℤ))^[d + 1] f n = 0) (y : ℤ) (n : ℕ) :
    f (y + n) = (newton f d y).eval ((y + n : ℤ) : R) := by
  have value := shift_eq_sum_fwdDiff_iter (1 : ℤ) f n y
  simp only [nsmul_eq_mul, mul_one] at value
  rw [value, newton_eval]
  rcases le_total n d with hnd | hdn
  · refine sum_subset (range_subset_range.mpr (Nat.succ_le_succ hnd)) ?_
    intro k _ hk
    rw [mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (Nat.le_of_not_lt hk), Nat.cast_zero, zero_mul]
  · symm
    refine sum_subset (range_subset_range.mpr (Nat.succ_le_succ hdn)) ?_
    intro k _ hk
    rw [mem_range] at hk
    rw [iter_eq_zero_of_le h (Nat.le_of_not_lt hk), mul_zero]

private theorem on_ray [CharZero R] {f : ℤ → R} {d : ℕ}
    (h : ∀ n, (fwdDiff (1 : ℤ))^[d + 1] f n = 0) {y z : ℤ} (le : y ≤ z) :
    f z = (newton f d y).eval (z : R) := by
  have orig := eq_newton_eval h y (z - y).toNat
  rw [show y + ((z - y).toNat : ℤ) = z by omega] at orig
  exact orig

theorem newton_eq_newton [CharZero R] {f : ℤ → R} {d : ℕ}
    (h : ∀ n, (fwdDiff (1 : ℤ))^[d + 1] f n = 0) (y y' : ℤ) :
    newton f d y = newton f d y' := by
  apply Polynomial.eq_of_infinite_eval_eq
  let start := max y y'
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((start + n : ℤ) : R)) ?_ ?_
  · intro i j hij
    have eq : start + (i : ℤ) = start + (j : ℤ) := Int.cast_injective hij
    omega
  · intro n
    have lo : y ≤ start + (n : ℤ) := by omega
    have hi : y' ≤ start + (n : ℤ) := by omega
    exact (on_ray h lo).symm.trans (on_ray h hi)

theorem exists_polynomial [CharZero R] {f : ℤ → R} {d : ℕ}
    (h : ∀ n, (fwdDiff (1 : ℤ))^[d + 1] f n = 0) :
    ∃ p : R[X], p.natDegree ≤ d ∧ ∀ n : ℤ, f n = p.eval (n : R) := by
  refine ⟨newton f d 0, natDegree_newton_le f d 0, fun z => ?_⟩
  rw [newton_eq_newton h 0 z]
  exact on_ray h le_rfl

theorem iter_eq_zero_of_polynomial {f : ℤ → R} {d : ℕ} (p : R[X]) (hp : p.natDegree ≤ d)
    (hf : ∀ n : ℤ, f n = p.eval (n : R)) (n : ℤ) :
    (fwdDiff (1 : ℤ))^[d + 1] f n = 0 := by
  have restrict (k : ℕ) (z : ℤ) :
      (fwdDiff (1 : ℤ))^[k] f z =
        (fwdDiff (1 : R))^[k] (fun x => p.eval x) (z : R) := by
    induction k generalizing z with
    | zero => exact hf z
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change (fwdDiff (1 : ℤ))^[k] f (z + 1) - (fwdDiff (1 : ℤ))^[k] f z = _
      rw [ih, ih, Int.cast_add, Int.cast_one]
      rfl
  rw [restrict, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hp)]
  rfl

theorem main [CharZero R] (f : ℤ → R) (d : ℕ) :
    (∀ n : ℤ, (fwdDiff (1 : ℤ))^[d + 1] f n = 0) ↔
      ∃ p : Polynomial R, p.natDegree ≤ d ∧ ∀ n : ℤ, f n = p.eval (n : R) :=
  ⟨exists_polynomial, fun ⟨p, hp, hf⟩ n => iter_eq_zero_of_polynomial p hp hf n⟩

end P2mNewton

theorem _root_.fwdDiff_iter_succ_eq_zero_iff_exists_polynomial_natDegree_le
    {R : Type*} [Field R] [CharZero R] (f : ℤ → R) (d : ℕ) :
    (∀ n : ℤ, (fwdDiff (1 : ℤ))^[d + 1] f n = 0) ↔
      ∃ p : Polynomial R, p.natDegree ≤ d ∧ ∀ n : ℤ, f n = p.eval (n : R) :=
  P2mNewton.main f d
end fwdDiff_iter_succ_eq_zero_iff_exists_polynomial_natDegree_le
end AlgebraicCurves.Foundations.Polynomial.Proofs
end ProofImplementation
