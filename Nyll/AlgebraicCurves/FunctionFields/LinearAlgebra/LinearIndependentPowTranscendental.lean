/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.Algebraic.Basic

/-! # Linear independence of powers of a transcendental element -/

@[expose] public section

open scoped Polynomial

namespace AlgebraicCurve

/-- The powers of an element are linearly independent exactly when polynomial evaluation
at that element is injective. -/
theorem transcendental_iff_linearIndependent_pow
    {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {x : A} :
    Transcendental K x ↔ LinearIndependent K (fun n : ℕ => x ^ n) := by
  rw [transcendental_iff_injective, linearIndependent_iff_injective_finsuppLinearCombination]
  let repr := (Polynomial.basisMonomials K).repr.symm
  let eval := (Polynomial.aeval x : K[X] →ₐ[K] A).toLinearMap
  have hcomb : Finsupp.linearCombination K (fun n : ℕ => x ^ n) =
      eval.comp repr.toLinearMap := by
    ext n
    simp only [Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, repr, Module.Basis.repr_symm_single_one, eval,
      Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow,
      AlgHom.toLinearMap_apply, map_pow, Polynomial.aeval_X]
  rw [hcomb]
  change Function.Injective eval ↔ Function.Injective (eval ∘ repr)
  exact (Function.Injective.of_comp_iff' eval repr.bijective).symm

alias ⟨linearIndependent_pow_of_transcendental, transcendental_of_linearIndependent_pow⟩ :=
  transcendental_iff_linearIndependent_pow

end AlgebraicCurve
