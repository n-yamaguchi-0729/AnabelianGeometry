/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineIsomParameter
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Coefficient equations from a bounded family of regular functions -/

@[expose] public section

noncomputable section

universe u

open MvPolynomial
open scoped BigOperators

namespace AnabelianGeometry.WeightFiltration

/-- A finite bounded-pole family spanning the coefficients of the original
equations supplies actual scalar polynomials for the parameter scheme. -/
theorem exists_markedIsomEquationCoefficients_of_coeff_mem_span
    {R D V E C₀ : Type u} [CommRing R] [CommRing D] [Algebra R D] [Fintype C₀]
    (equation : E → MvPolynomial V D) (b : C₀ → D)
    (hb : ∀ e d, (equation e).coeff d ∈ Submodule.span R (Set.range b)) :
    ∃ coeffs : MarkedIsomEquationCoefficients (R := R) (C₀ := C₀) equation,
      coeffs.elements = b := by
  classical
  choose weights hweights using fun e d => (Submodule.mem_span_range_iff_exists_fun R).mp (hb e d)
  let polys (e : E) (i : C₀) : MvPolynomial V R :=
    ∑ d ∈ (equation e).support, monomial d (weights e d i)
  refine ⟨⟨b, polys, ?_⟩, rfl⟩
  intro e
  calc
    equation e = ∑ d ∈ (equation e).support, monomial d ((equation e).coeff d) :=
      MvPolynomial.as_sum _
    _ = ∑ d ∈ (equation e).support, ∑ i,
        monomial d (b i * algebraMap R D (weights e d i)) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← hweights e d, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, mul_comm]
    _ = ∑ i, C (b i) * MvPolynomial.map (algebraMap R D) (polys e i) := by
      simp only [polys, map_sum, Finset.mul_sum, map_monomial, C_mul_monomial]
      exact Finset.sum_comm

end AnabelianGeometry.WeightFiltration
