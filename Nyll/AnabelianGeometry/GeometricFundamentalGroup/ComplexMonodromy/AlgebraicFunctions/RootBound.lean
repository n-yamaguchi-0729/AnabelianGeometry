/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Basic

/-!
# A continuous bound for roots of a monic family

The sum of coefficient norms bounds the maximum entering Cauchy's
estimate. This gives a majorant depending continuously on the
parameter and uniformly bounds the roots above compact sets.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Polynomial

variable {K : Type*} [Field K] [Algebra K ℂ]

/-- A continuous majorant for the norms of the roots of a monic
polynomial after specializing its parameter. -/
noncomputable def rootMajorant (P : K[X][X]) (z : ℂ) : ℝ :=
  (∑ i ∈ Finset.range P.natDegree, ‖aeval z (P.coeff i)‖) + 1

/-- The root majorant is continuous, including at branch points. -/
theorem continuous_rootMajorant (P : K[X][X]) : Continuous (rootMajorant P) :=
  (continuous_finsetSum _ (fun i _ ↦ (P.coeff i).differentiable_aeval.continuous.norm)).add
    continuous_const

/-- Cauchy's root bound for a monic bivariate polynomial specialized
in its first variable. -/
theorem norm_le_rootMajorant {P : K[X][X]} (hm : P.Monic) {z y : ℂ}
    (hy : P.eval₂ (aeval z : K[X] →ₐ[K] ℂ).toRingHom y = 0) :
    ‖y‖ ≤ rootMajorant P z := by
  let φ := (aeval z : K[X] →ₐ[K] ℂ).toRingHom
  have hroot : (P.map φ).IsRoot y := by
    rw [eval₂_eq_eval_map] at hy
    exact hy
  have h : ‖y‖₊ ≤ (∑ i ∈ Finset.range P.natDegree, ‖aeval z (P.coeff i)‖₊) + 1 := by
    refine (hroot.norm_lt_cauchyBound (hm.map φ).ne_zero).le.trans ?_
    rw [cauchyBound, (hm.map φ).leadingCoeff, nnNorm_one, div_one, hm.natDegree_map]
    refine add_le_add_left (Finset.sup_le fun i hi ↦ ?_) _
    rw [coeff_map]
    exact Finset.single_le_sum (f := fun j ↦ ‖aeval z (P.coeff j)‖₊)
      (fun _ _ ↦ bot_le) hi
  unfold rootMajorant
  simpa only [NNReal.coe_add, NNReal.coe_sum, NNReal.coe_one, coe_nnNorm] using
    (NNReal.coe_le_coe.mpr h)

/-- Over a compact set of parameters, all complex roots of all
specializations of the monic polynomial have uniformly bounded norm. -/
theorem exists_uniform_root_bound {t : Set ℂ} (ht : IsCompact t)
    {P : K[X][X]} (hm : P.Monic) :
    ∃ C : ℝ, ∀ z ∈ t, ∀ y : ℂ, P.eval₂ (aeval z : K[X] →ₐ[K] ℂ).toRingHom y = 0 → ‖y‖ ≤ C := by
  obtain ⟨C, hC⟩ := ht.bddAbove_image (continuous_rootMajorant P).continuousOn
  exact ⟨C, fun z hz _ hy ↦ (norm_le_rootMajorant hm hy).trans (hC ⟨z, hz, rfl⟩)⟩

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
