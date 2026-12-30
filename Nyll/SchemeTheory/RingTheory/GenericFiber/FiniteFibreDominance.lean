/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! # Finite extensions in equal finite dimension -/

public section

namespace Algebra.FiniteFibre

open scoped nonZeroDivisors ENat

variable {A B : Type*} [CommRing A] [CommRing B]

private theorem dimension_bound [Algebra A B] [Algebra.IsIntegral A B] {a : A}
    (ha : algebraMap A B a = 0) :
    ringKrullDim B ≤ ringKrullDim (A ⧸ Ideal.span {a}) := by
  rw [ringKrullDim_quotient]
  let g : PrimeSpectrum B → PrimeSpectrum.zeroLocus (R := A) (Ideal.span {a}) :=
    fun p => ⟨⟨p.asIdeal.under A, inferInstance⟩, by
      change Ideal.span {a} ≤ p.asIdeal.under A
      rw [Ideal.span_singleton_le_iff_mem]
      change algebraMap A B a ∈ p.asIdeal
      rw [ha]
      exact p.asIdeal.zero_mem⟩
  apply Order.krullDim_le_of_strictMono g
  intro p q hp
  change p.asIdeal.under A < q.asIdeal.under A
  exact Ideal.IsIntegral.under_lt_under (show p.asIdeal < q.asIdeal from hp)

/-- A finite morphism between affines of equal finite dimension dominates a domain. -/
theorem injective_of_finite_of_dim [IsDomain A] (f : A →+* B) (hf : f.Finite)
    {n : ℕ} (ha : ringKrullDim A = n) (hb : ringKrullDim B = n) :
    Function.Injective f := by
  let : Algebra A B := f.toAlgebra
  have : Module.Finite A B := hf
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  intro x y he
  by_contra h
  have hn : x - y ∈ A⁰ := mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr h)
  have hz : algebraMap A B (x - y) = 0 := by
    change f (x - y) = 0
    rw [map_sub, he, sub_self]
  have hd := (add_le_add_left (dimension_bound hz) 1).trans
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hn)
  rw [ha, hb] at hd
  have hh : n + 1 ≤ n := by exact_mod_cast hd
  exact (Nat.not_succ_le_self n) hh

end Algebra.FiniteFibre
