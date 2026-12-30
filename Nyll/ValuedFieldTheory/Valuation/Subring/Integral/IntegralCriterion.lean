/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Integrality detected by the original valuation subrings

Reversing a polynomial yields the inverse-adjoin criterion. The valuation-subring
criterion follows from Mathlib’s integral-closure intersection theorem.
-/

@[expose] public section

open Polynomial

/-- If a nonzero field element is a polynomial in its inverse over the given algebra,
then the element is integral over the same coefficient ring. -/
theorem Algebra.isIntegral_of_mem_adjoin_inv {A F : Type*} [CommRing A] [Field F] [Algebra A F]
    {z : F} (hz0 : z ≠ 0) (hmem : z ∈ Algebra.adjoin A ({z⁻¹} : Set F)) : IsIntegral A z := by
  obtain ⟨p, hp⟩ := (Algebra.adjoin_singleton_eq_range_aeval A z⁻¹).le hmem
  let : Invertible (z⁻¹) := invertibleOfNonzero (inv_ne_zero hz0)
  have hrev := eval₂_reverse_mul_pow (algebraMap A F) z⁻¹ p
  change aeval z⁻¹ p = z at hp
  simp only [invOf_eq_inv, inv_inv, ← aeval_def, hp] at hrev
  have heval : aeval z p.reverse = z ^ (p.natDegree + 1) := calc
    aeval z p.reverse = (aeval z p.reverse * z⁻¹ ^ p.natDegree) * z ^ p.natDegree := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0, one_pow, mul_one]
    _ = z ^ (p.natDegree + 1) := by rw [hrev, pow_succ']
  have hdeg : p.reverse.degree < (p.natDegree + 1 : ℕ) := by
    refine p.reverse.degree_le_natDegree.trans_lt ?_
    exact_mod_cast p.reverse_natDegree_le.trans_lt (Nat.lt_succ_self _)
  refine ⟨X ^ (p.natDegree + 1) - p.reverse, monic_X_pow_sub hdeg, ?_⟩
  change aeval z (X ^ (p.natDegree + 1) - p.reverse) = 0
  rw [map_sub, map_pow, aeval_X, heval, sub_self]

/-- An element belonging to every valuation subring containing the specified subring
is integral over that same subring. -/
theorem Subring.isIntegral_of_mem_all_valuationSubrings {F : Type*} [Field F]
    (A : Subring F) (z : F)
    (h : ∀ V : ValuationSubring F, A ≤ V.toSubring → z ∈ V) : IsIntegral A z := by
  have hz : z ∈ ⨅ V : {V : ValuationSubring F // (A : Set F) ⊆ V.toSubring},
      V.val.toSubring := Subring.mem_iInf.mpr fun V => h V.val V.property
  rw [iInf_valuationSubring_superset, Subring.closure_eq A] at hz
  exact hz
