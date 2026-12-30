/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Lagrange

/-! # Laurent polynomial units and unit polynomial values -/

@[expose] public section

open scoped Polynomial LaurentPolynomial

universe u

namespace LaurentPolynomial

/-- Over a domain, each Laurent polynomial unit is a unit coefficient times a power of `T`. -/
theorem isUnit_iff_exists_C_mul_T
    {R : Type u} [CommRing R] [IsDomain R] (f : R[T;T⁻¹]) :
    IsUnit f ↔ ∃ (c : Rˣ) (n : ℤ), f = C (c : R) * T n := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨a, P, hP⟩ := exists_T_pow (u : R[T;T⁻¹])
    obtain ⟨b, Q, hQ⟩ := exists_T_pow (↑u⁻¹ : R[T;T⁻¹])
    have hPQ : P * Q = Polynomial.X ^ (a + b) := by
      apply Polynomial.toLaurent_injective
      rw [map_mul, hP, hQ, Polynomial.toLaurent_X_pow, mul_mul_mul_comm, Units.mul_inv, one_mul,
        ← T_add, Nat.cast_add]
    have hProd : P * Q ≠ 0 := hPQ ▸ pow_ne_zero _ Polynomial.X_ne_zero
    have hP₀ := left_ne_zero_of_mul hProd
    have hQ₀ := right_ne_zero_of_mul hProd
    have hdeg := congrArg Polynomial.natDegree hPQ
    rw [Polynomial.natDegree_mul hP₀ hQ₀, Polynomial.natDegree_X_pow] at hdeg
    have htrail := congrArg Polynomial.natTrailingDegree hPQ
    rw [Polynomial.natTrailingDegree_mul hP₀ hQ₀, Polynomial.natTrailingDegree_X_pow] at htrail
    have hd : P.natTrailingDegree = P.natDegree := by
      have hp := P.natTrailingDegree_le_natDegree
      have hq := Q.natTrailingDegree_le_natDegree
      omega
    have hm : P = Polynomial.C P.leadingCoeff * Polynomial.X ^ P.natDegree := by
      ext i
      rw [Polynomial.coeff_C_mul_X_pow]
      obtain hi | rfl | hi := lt_trichotomy i P.natDegree
      · rw [ite_eq_right hi.ne, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hd ▸ hi)]
      · rw [ite_eq_left rfl, Polynomial.leadingCoeff]
      · rw [ite_eq_right hi.ne', Polynomial.coeff_eq_zero_of_natDegree_lt hi]
    have hunit : IsUnit P.leadingCoeff := by
      apply isUnit_of_mul_isUnit_left (y := Q.leadingCoeff)
      rw [← Polynomial.leadingCoeff_mul, hPQ, (Polynomial.monic_X_pow _).leadingCoeff]
      exact isUnit_one
    refine ⟨hunit.unit, (P.natDegree : ℤ) - a, ?_⟩
    calc
      (u : R[T;T⁻¹]) = P.toLaurent * T (-(a : ℤ)) := by
        rw [hP, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
      _ = C (hunit.unit : R) * T ((P.natDegree : ℤ) - a) := by
        rw [hunit.unit_spec]
        nth_rw 1 [hm]
        rw [Polynomial.toLaurent_C_mul_X_pow, mul_assoc, ← T_add, sub_eq_add_neg]
  · rintro ⟨c, n, rfl⟩
    exact ((Units.isUnit c).map C).mul (isUnit_T n)

end LaurentPolynomial

namespace Polynomial

/-- A polynomial with a unit coefficient takes a unit value on a family of more distinct
residue classes than its degree. -/
theorem exists_isUnit_aeval_of_sub_mem_maximalIdeal_imp_eq
    {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S] [IsLocalRing S]
    (D : Polynomial R) (hD : ∃ i, IsUnit (D.coeff i))
    (x : Fin (D.natDegree + 1) → S) (hx : ∀ i j, x i - x j ∈ IsLocalRing.maximalIdeal S → i = j) :
    ∃ i, IsUnit (Polynomial.aeval (x i) D) := by
  classical
  let r := (IsLocalRing.residue S).comp (algebraMap R S)
  let P := D.map r
  let z (i : Fin (D.natDegree + 1)) := IsLocalRing.residue S (x i)
  have hz : Function.Injective z := fun i j hij ↦ hx i j (Ideal.Quotient.eq.mp hij)
  have hdeg : P.degree < ((Finset.univ : Finset (Fin (D.natDegree + 1))).card : ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact P.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (natDegree_map_le.trans_lt (Nat.lt_succ_self _)))
  have hev (i : Fin (D.natDegree + 1)) :
      P.eval (z i) = IsLocalRing.residue S (Polynomial.aeval (x i) D) := by
    simp only [P, eval_map, z, aeval_def, hom_eval₂, r]
  by_contra h
  have hP : P = 0 :=
    eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hz.injOn hdeg fun i _ ↦ by
      rw [hev]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr
        (fun hunit ↦ h ⟨i, hunit⟩))
  obtain ⟨i, hi⟩ := hD
  have hcoef := congrArg (fun f : Polynomial (IsLocalRing.ResidueField S) ↦ f.coeff i) hP
  dsimp only [P] at hcoef
  rw [coeff_map, coeff_zero] at hcoef
  exact (hi.map r).ne_zero hcoef

end Polynomial
