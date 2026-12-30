/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.AlgebraicFunctions.Difference
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Differentiability of continuous branches

At a simple root, a continuous solution of a polynomial equation is
differentiable. We express its slope using the divided difference in
the value variable and the ordinary slope in the parameter variable.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Filter Polynomial
open scoped Topology

variable {K E : Type*} [Field K] [NontriviallyNormedField E] [Algebra K E]

/-- Differentiability of a continuous local solution at a simple root. -/
theorem differentiableAt_of_simple_root {P : K[X][X]} {g : E → E} {x : E}
    (hc : ContinuousAt g x) (hp : ∀ᶠ z in 𝓝 x, evalPair z (g z) P = 0)
    (hn : evalPair x (g x) (derivative P) ≠ 0) : DifferentiableAt E g x := by
  obtain ⟨B, hB, hb, he⟩ := exists_continuous_divided_difference P hc
  have hn' : B x ≠ 0 := by rw [hb]; exact hn
  let F := fun z ↦ evalPair z (g x) P
  have hf : DifferentiableAt E F x := differentiable_evalPair_left P (g x) x
  have h0 : F x = 0 := hp.self_of_nhds
  have ht := hf.hasDerivAt.tendsto_slope.neg.div
    (hB.tendsto.mono_left nhdsWithin_le_nhds) hn'
  suffices h : HasDerivAt g (-deriv F x / B x) x from h.differentiableAt
  refine hasDerivAt_iff_tendsto_slope.mpr (ht.congr' ?_)
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds,
    (hB.eventually_ne hn').filter_mono nhdsWithin_le_nhds] with z hz hne
  have hh : -(F z) = (g z - g x) * B z :=
    (eq_neg_of_add_eq_zero_right ((he z).symm.trans hz)).symm
  change -(slope F x z) / B z = slope g x z
  rw [slope_def_field, slope_def_field, h0, sub_zero, ← neg_div, div_right_comm, hh,
    mul_div_cancel_right₀ _ hne]

/-- A continuous solution of a monic polynomial equation in
characteristic zero is differentiable away from finitely many points. -/
theorem eventually_differentiableAt_of_continuous_integral [CharZero E] {s : Set E}
    (hs : s.Finite) {g : E → E} (hc : ContinuousOn g sᶜ) {P : K[X][X]}
    (hm : P.Monic) (hp : ∀ z ∈ sᶜ, evalPair z (g z) P = 0) :
    ∀ᶠ z in cofinite, DifferentiableAt E g z := by
  obtain ⟨Q, hPQ, hQ⟩ := exists_equation_with_simple_fibers E hm
  have he (z : E) (hz : z ∈ sᶜ) := hPQ z _ (hp z hz)
  filter_upwards [hs.compl_mem_cofinite, hQ] with z hz hn
  have hu := hs.isClosed.isOpen_compl.mem_nhds hz
  exact differentiableAt_of_simple_root (P := Q) (hc.continuousAt hu)
    ((eventually_mem_set.mpr hu).mono he) (hn _ (he z hz))

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
