/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Normalizing products of nonzero linear factors

The identity retains the given multiset with all multiplicities. It uses only a field
and the nonvanishing of its entries, and also applies to the empty multiset.
-/

@[expose] public section

namespace Polynomial

variable {L : Type*} [Field L]

/-- Separate the scalar factor from the linear factors at nonzero roots. -/
theorem prod_X_sub_C_eq_C_mul_prod_one_sub (s : Multiset L) (hs : ∀ ρ ∈ s, ρ ≠ 0) :
    (s.map fun ρ => (X - C ρ : L[X])).prod =
      C (s.map fun ρ => -ρ).prod *
        ((s.map fun ρ => ρ⁻¹).map fun r => (1 - C r * X : L[X])).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, C_1, mul_one]
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ ρ ∈ s, ρ ≠ 0 := fun ρ hρ => hs ρ (Multiset.mem_cons_of_mem hρ)
    have hfactor : X - C a = C (-a) * (1 - C a⁻¹ * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ ha]
      rw [show (C (-1) : L[X]) = -1 by rw [C_neg, C_1],
        C_neg, neg_mul, one_mul, sub_neg_eq_add, sub_eq_add_neg, add_comm]
    simp only [Multiset.map_cons, Multiset.prod_cons, C_mul, ih hs', hfactor]
    ac_rfl

end Polynomial
