/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Descending polynomial coefficients

A polynomial over an extension field that takes values in the base
field at infinitely many base points descends. Apply a linear
projection to the coefficients and use polynomial uniqueness.
For the application to integral functions, algebraic closedness
ensures that every value over a base point lies in the base field.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- A solution of a monic equation over an algebraically closed base
field takes a value in that field above every base point. -/
theorem mem_range_of_integral_at_algebraMap [IsAlgClosed K]
    {P : K[X][X]} (hm : P.Monic) (a : K) {w : E}
    (hw : P.eval₂ (aeval (algebraMap K E a) : K[X] →ₐ[K] E).toRingHom w = 0) :
    w ∈ (algebraMap K E).range := by
  have he : (aeval (algebraMap K E a) : K[X] →ₐ[K] E).toRingHom =
      (algebraMap K E).comp (evalRingHom a) := by
    apply RingHom.ext
    intro p
    exact eval₂_at_apply (p := p) (algebraMap K E) a
  rw [he, eval₂_eq_eval_map, ← map_map] at hw
  exact (IsAlgClosed.splits (P.map (evalRingHom a))).mem_range_of_isRoot
    (hm.map _).ne_zero hw

/-- A linear functional on the extension field acts coefficientwise on
polynomials, and the resulting polynomial computes its action on values
at base points. -/
theorem exists_projected_polynomial (φ : E →ₗ[K] K) (p : E[X]) :
    ∃ q : K[X], ∀ t, eval t q = φ (eval (algebraMap K E t) p) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨q, hq⟩ := hp
    obtain ⟨s, hs⟩ := hr
    exact ⟨q + s, fun t ↦ by rw [eval_add, hq, hs, eval_add, map_add]⟩
  | monomial n a =>
    refine ⟨monomial n (φ a), fun t ↦ ?_⟩
    rw [eval_monomial, eval_monomial, ← map_pow, mul_comm a, ← Algebra.smul_def,
      map_smul, smul_eq_mul, mul_comm]

/-- Descent of a polynomial from its values at infinitely many
points rational over the base field. -/
theorem exists_polynomial_of_values_mem_range (p : E[X]) {s : Set K} (hs : s.Infinite)
    (hp : ∀ t ∈ s, eval (algebraMap K E t) p ∈ (algebraMap K E).range) :
    ∃ q : K[X], p = q.map (algebraMap K E) := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : E) ≠ 0)
  obtain ⟨q, hq⟩ := exists_projected_polynomial φ p
  refine ⟨q, eq_of_infinite_eval_eq _ _ ((hs.image (algebraMap K E).injective.injOn).mono ?_)⟩
  rintro _ ⟨t, ht, rfl⟩
  change eval (algebraMap K E t) p = eval (algebraMap K E t) (q.map (algebraMap K E))
  obtain ⟨a, ha⟩ := hp t ht
  have h : φ (algebraMap K E a) = a := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hφ, smul_eq_mul, mul_one]
  rw [eval_map_apply, hq, ← ha, h]

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
