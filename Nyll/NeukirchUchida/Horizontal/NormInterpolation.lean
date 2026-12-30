/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Recovering a polynomial from products of specializations

If all products of shifted conjugate values are in the base field,
the values are algebraic of degree bounded by the number of factors.
The other conjugates need not be distinct.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Polynomial IntermediateField Module

variable (R : Type*) {E I : Type*} [Field R] [Field E] [CharZero R] [Algebra R E]
    [Fintype I]

/-- Interpolate the characteristic polynomial with multiplicities. -/
theorem polynomial_of_products (z : I → E)
    (h : ∀ n : ℕ, ∃ c : R, algebraMap R E c = ∏ i, ((n : E) - z i)) :
    ∃ p : R[X], p.map (algebraMap R E) = ∏ i, (X - C (z i)) ∧
      p.natDegree = Fintype.card I ∧ p ≠ 0 := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap R E).injective
  let s := Finset.range (Fintype.card I + 1)
  let v (n : ℕ) : R := n
  have hv : Set.InjOn v s := Nat.cast_injective.injOn
  choose c hc using h
  let p := Lagrange.interpolate s v c
  let q := ∏ i, (X - C (z i))
  have hq : q.Monic := monic_prod_X_sub_C z _
  have hd : q.natDegree = Fintype.card I := by
    unfold q
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp only [natDegree_sub_C, natDegree_X, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one]
  have he : p.map (algebraMap R E) = q := by
    apply eq_of_degrees_lt_of_eval_index_eq s
      (show Set.InjOn (fun n : ℕ ↦ (n : E)) s from Nat.cast_injective.injOn)
    · exact lt_of_le_of_lt degree_map_le (Lagrange.degree_interpolate_lt c hv)
    · rw [degree_eq_natDegree hq.ne_zero, hd, show s.card = _ from Finset.card_range _]
      exact_mod_cast Nat.lt_succ_self _
    intro n hn
    have hv' : (n : E) = algebraMap R E (v n) := (map_natCast _ _).symm
    unfold p
    rw [hv', eval_map_apply, Lagrange.eval_interpolate_at_node c hv hn, hc]
    simp only [map_natCast, eval_prod, eval_sub, eval_X, eval_C, v, q]
  refine ⟨p, he, ?_, fun e ↦ hq.ne_zero (by rw [← he, e, Polynomial.map_zero])⟩
  rw [← natDegree_map (algebraMap R E), he, hd]

/-- Each observed value generates an extension of degree at most the
number of simultaneous observations. -/
theorem degree_of_products (z : I → E)
    (h : ∀ n : ℕ, ∃ c : R, algebraMap R E c = ∏ i, ((n : E) - z i)) (i : I) :
    IsIntegral R (z i) ∧ finrank R R⟮z i⟯ ≤ Fintype.card I := by
  obtain ⟨p, he, hd, hp⟩ := polynomial_of_products R z h
  have hz : aeval (z i) p = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, he, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_sub, eval_X, eval_C, sub_self])
  have hi : IsIntegral R (z i) := (show IsAlgebraic R (z i) from ⟨p, hp, hz⟩).isIntegral
  refine ⟨hi, ?_⟩
  rw [adjoin.finrank hi, ← hd]
  exact natDegree_le_of_dvd (minpoly.dvd R (z i) hz) hp

end Nyll.NeukirchUchida.Horizontal
