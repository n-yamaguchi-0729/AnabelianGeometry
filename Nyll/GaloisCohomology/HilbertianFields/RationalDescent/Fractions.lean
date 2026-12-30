/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.RationalDescent.GenericPoints
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Specialization of rational functions at a point

A pair of values is represented by one fraction whose denominator does
not vanish at the specialization. This relation suffices for transporting
identities without choosing a common localization of the polynomial ring.
-/

@[expose] public section

namespace HilbertianFields.RationalDescent

open MvPolynomial

variable {L E ι : Type*} [Field L] [Field E] [Algebra L E]
  {x : ι → E} {t : ι → L} {a b : E} {v w : L}

/-- The rational function with value `a` at the generic point `x` can be
evaluated at `t`, with value `v`. We use products to clear the denominator. -/
def Specializes (x : ι → E) (t : ι → L) (a : E) (v : L) : Prop :=
  ∃ P Q : MvPolynomial ι L, eval t Q ≠ 0 ∧
    aeval x P = a * aeval x Q ∧ eval t P = v * eval t Q

/-- A rational function admits a fraction with nonzero denominator,
including when its value is zero. -/
theorem exists_fraction (h : a ∈ IntermediateField.adjoin L (Set.range x)) :
    ∃ P Q : MvPolynomial ι L, aeval x Q ≠ 0 ∧ aeval x P = a * aeval x Q := by
  obtain ⟨P, Q, he⟩ := (IntermediateField.mem_adjoin_range_iff L x a).mp h
  by_cases hQ : aeval x Q = 0
  · rw [hQ, div_zero] at he
    exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, he, zero_mul]⟩
  exact ⟨P, Q, hQ, ((eq_div_iff hQ).mp he).symm⟩

namespace Specializes

/-- A constant specializes to itself. -/
theorem const (c : L) : Specializes x t (algebraMap L E c) c := by
  refine ⟨C c, 1, by rw [map_one]; exact one_ne_zero, ?_, ?_⟩
  · rw [aeval_C, map_one, mul_one]
  · rw [eval_C, map_one, mul_one]

/-- The zero rational function specializes to zero. -/
theorem zero : Specializes x t 0 0 := by
  simpa only [map_zero] using const (x := x) (t := t) 0

/-- Specialization respects products. -/
theorem mul (ha : Specializes x t a v) (hb : Specializes x t b w) :
    Specializes x t (a * b) (v * w) := by
  obtain ⟨P, Q, hQ, ha, hv⟩ := ha
  obtain ⟨R, S, hS, hb, hw⟩ := hb
  refine ⟨P * R, Q * S, by rw [map_mul]; exact mul_ne_zero hQ hS, ?_, ?_⟩
  · rw [map_mul, map_mul, ha, hb, mul_mul_mul_comm]
  · rw [map_mul, map_mul, hv, hw, mul_mul_mul_comm]

/-- Specialization respects sums. -/
theorem add (ha : Specializes x t a v) (hb : Specializes x t b w) :
    Specializes x t (a + b) (v + w) := by
  obtain ⟨P, Q, hQ, ha, hv⟩ := ha
  obtain ⟨R, S, hS, hb, hw⟩ := hb
  refine ⟨P * S + R * Q, Q * S, by rw [map_mul]; exact mul_ne_zero hQ hS, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul, ha, hb, add_mul, mul_assoc, mul_assoc,
      mul_comm (aeval x S)]
  · rw [map_add, map_mul, map_mul, map_mul, hv, hw, add_mul, mul_assoc, mul_assoc,
      mul_comm (eval t S)]

/-- An identity with zero at an algebraically independent tuple persists
under specialization. -/
theorem eq_zero (h : Specializes x t 0 v) (hx : AlgebraicIndependent L x) : v = 0 := by
  obtain ⟨P, Q, hQ, he, hv⟩ := h
  have hp : P = 0 := hx (by rw [he, zero_mul, map_zero])
  rw [hp, map_zero] at hv
  exact (mul_eq_zero.mp hv.symm).resolve_right hQ

/-- A specialization of the multiplicative identity is the identity. -/
theorem eq_one (h : Specializes x t 1 v) (hx : AlgebraicIndependent L x) : v = 1 := by
  obtain ⟨P, Q, hQ, he, hv⟩ := h
  have hp : P = Q := hx (by rw [he, one_mul])
  apply mul_right_cancel₀ hQ
  rw [← hv, hp, one_mul]

end Specializes

end HilbertianFields.RationalDescent
