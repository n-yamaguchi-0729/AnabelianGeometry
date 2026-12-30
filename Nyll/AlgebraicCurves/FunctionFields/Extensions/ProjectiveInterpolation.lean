/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CoefficientProjection
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Projective interpolation from scalar nodes -/

public section

universe u

open Finset

namespace Polynomial

variable {K : Type u} {E : Type*} [Field K] [Field E] [Algebra K E]

private theorem degree_lt_of_natDegree_lt {P : E[X]} {n : ℕ} (h : P.natDegree < n) :
    P.degree < n :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

/-- If the values of two polynomials are proportional by a scalar at
more points than the sum of their degrees, their cross-products with
the corresponding coefficient projections agree identically. -/
theorem projective_interpolation (f : E →ₗ[K] K) {P Q : E[X]} (s : Finset K)
    (hd : P.natDegree + Q.natDegree < s.card)
    (h : ∀ c ∈ s, ∃ u : K, Q.eval (algebraMap K E c) = u • P.eval (algebraMap K E c)) :
    P * (projectCoefficients f Q).map (algebraMap K E) =
      Q * (projectCoefficients f P).map (algebraMap K E) := by
  apply eq_of_degrees_lt_of_eval_index_eq s (algebraMap K E).injective.injOn
  · apply degree_lt_of_natDegree_lt
    exact lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add le_rfl
      (natDegree_map_le.trans (natDegree_projectCoefficients_le f Q)))) hd
  · apply degree_lt_of_natDegree_lt
    rw [Nat.add_comm] at hd
    exact lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add le_rfl
      (natDegree_map_le.trans (natDegree_projectCoefficients_le f P)))) hd
  intro c hc
  obtain ⟨u, hu⟩ := h c hc
  rw [eval_mul, eval_mul, eval_map_apply, eval_map_apply, eval_projectCoefficients,
    eval_projectCoefficients, hu, _root_.map_smul, smul_eq_mul, _root_.map_mul, Algebra.smul_def,
    ← mul_assoc, mul_comm _ (algebraMap K E u)]

/-- Polynomial descent from scalar values at more points than the
degree. This also applies to finite coefficient fields. -/
theorem eq_map_of_constant_values {P : E[X]} (s : Finset K) (hd : P.natDegree < s.card)
    (h : ∀ c ∈ s, P.eval (algebraMap K E c) ∈ Set.range (algebraMap K E)) :
    ∃ Q : K[X], Q.map (algebraMap K E) = P := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : E) ≠ 0)
  refine ⟨projectCoefficients f P, ?_⟩
  apply eq_of_degrees_lt_of_eval_index_eq s (algebraMap K E).injective.injOn
  · exact degree_lt_of_natDegree_lt
      ((natDegree_map_le.trans (natDegree_projectCoefficients_le f P)).trans_lt hd)
  · exact degree_lt_of_natDegree_lt hd
  intro c hc
  obtain ⟨d, hd⟩ := h c hc
  have he : f (algebraMap K E d) = d := by
    rw [show algebraMap K E d = d • (1 : E) by rw [Algebra.smul_def, mul_one],
      _root_.map_smul, hf, smul_eq_mul, mul_one]
  rw [eval_map_apply, eval_projectCoefficients, ← hd, he]

end Polynomial
