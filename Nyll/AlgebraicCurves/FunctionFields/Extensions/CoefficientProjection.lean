/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Linear coefficient projections of polynomials -/

@[expose] public section

universe u

open Finset

namespace Polynomial

variable {K : Type u} {E : Type*} [Field K] [Field E] [Algebra K E]

/-- Apply a linear functional to the coefficients. No multiplicativity
of the functional is required. -/
noncomputable def projectCoefficients (f : E →ₗ[K] K) (P : E[X]) : K[X] :=
  ∑ i ∈ P.support, C (f (P.coeff i)) * X ^ i

/-- Projection commutes with extracting each coefficient. -/
theorem coeff_projectCoefficients (f : E →ₗ[K] K) (P : E[X]) (n : ℕ) :
    (projectCoefficients f P).coeff n = f (P.coeff n) := by
  simp only [projectCoefficients, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq]
  by_cases hn : P.coeff n = 0
  · rw [hn, _root_.map_zero, ite_self]
  exact ite_eq_left (mem_support_iff.mpr hn)

/-- Projection cannot increase the degree. -/
theorem natDegree_projectCoefficients_le (f : E →ₗ[K] K) (P : E[X]) :
    (projectCoefficients f P).natDegree ≤ P.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_projectCoefficients, coeff_eq_zero_of_natDegree_lt hn, _root_.map_zero]

/-- A projection fixing the scalar one preserves monicity. -/
theorem Monic.projectCoefficients {f : E →ₗ[K] K} (hf : f 1 = 1) {P : E[X]} (h : P.Monic) :
    (Polynomial.projectCoefficients f P).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one _ (natDegree_projectCoefficients_le f P)
  rw [coeff_projectCoefficients, h.coeff_natDegree, hf]

/-- Projection commutes with evaluation at scalar points. -/
theorem eval_projectCoefficients (f : E →ₗ[K] K) (P : E[X]) (x : K) :
    (projectCoefficients f P).eval x = f (P.eval (algebraMap K E x)) := by
  rw [projectCoefficients, eval_finsetSum, eval_eq_sum, sum_def, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm (P.coeff i), ← _root_.map_pow,
    ← Algebra.smul_def, _root_.map_smul, smul_eq_mul, mul_comm]

end Polynomial
