/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.AlgebraicFunctions.Squarefree
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Filter.Cofinite

/-!
# Simple equations away from finitely many parameters

For any monic equation in characteristic zero there is another equation
vanishing at all its solutions whose fibers have only simple roots
outside a finite set. The exceptional set is controlled by a single
nonzero coefficient in the parameter ring.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Filter Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Evaluate a bivariate polynomial first at the parameter `z` and then
at the value `w` of the algebraic function. -/
noncomputable abbrev evalPair (z w : E) : K[X][X] →+* E :=
  eval₂RingHom (aeval z : K[X] →ₐ[K] E).toRingHom w

/-- A coefficient in the outer polynomial evaluates at the parameter alone. -/
theorem evalPair_C (z w : E) (a : K[X]) : evalPair z w (C a) = aeval z a :=
  eval₂_C _ _

/-- The outer variable evaluates at the second argument. -/
theorem evalPair_X (z w : E) : evalPair (K := K) z w X = w :=
  eval₂_X _ _

/-- A monic equation admits a generically simple replacement vanishing
on all its solutions, even when the original has repeated factors. -/
theorem exists_equation_with_simple_fibers (E : Type*) [Field E] [Algebra K E] [CharZero E]
    {P : K[X][X]} (hm : P.Monic) :
    ∃ Q : K[X][X], (∀ z w : E, evalPair z w P = 0 → evalPair z w Q = 0) ∧
      ∀ᶠ z in (cofinite : Filter E), ∀ w : E, evalPair z w Q = 0 →
        evalPair z w (derivative Q) ≠ 0 := by
  have : CharZero K := (algebraMap K E).charZero
  obtain ⟨Q, n, ⟨R, hR⟩, u, v, a, ha, he⟩ := exists_generically_separable_equation hm
  refine ⟨Q, fun z w hw ↦ ?_, ?_⟩
  · apply eq_zero_of_pow_eq_zero (n := n)
    rw [← map_pow, hR, map_mul, hw, zero_mul]
  · filter_upwards [(a.rootSet_finite E).compl_mem_cofinite] with z hz
    intro w hw hd
    have h := congrArg (evalPair z w) he
    rw [map_add, map_mul, map_mul, hw, hd, mul_zero, mul_zero, zero_add, evalPair_C] at h
    exact hz ((mem_rootSet_of_ne ha).mpr h.symm)

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
