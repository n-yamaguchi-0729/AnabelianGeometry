/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Removing a finite set of exceptional points

Extend a function differentiable off a finite set by its limits,
assuming a continuous majorant there. The extension agrees with the
original function at every point of continuity.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Filter
open scoped Topology

/-- Simultaneous removal of finitely many singularities of a complex
function bounded away from a finite set by a continuous majorant. -/
theorem exists_entire_of_eventually_differentiableAt {g : ℂ → ℂ}
    (hd : ∀ᶠ z in cofinite, DifferentiableAt ℂ g z)
    {B : ℂ → ℝ} (hc : Continuous B) (hb : ∀ᶠ z in cofinite, ‖g z‖ ≤ B z) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z, ContinuousAt g z → f z = g z := by
  let f := fun z ↦ limUnder (𝓝[≠] z) g
  have he (z : ℂ) (hz : ContinuousAt g z) : f z = g z :=
    (hz.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hef : f =ᶠ[cofinite] g := hd.mono fun z hz ↦ he z hz.continuousAt
  have hd' : ∀ᶠ z in cofinite, DifferentiableAt ℂ f z := by
    have ho : IsOpen {z | f z = g z} := isClosed_compl_iff.mp (eventually_cofinite.mp hef).isClosed
    filter_upwards [hd, hef] with z hz hev
    exact hz.congr_of_eventuallyEq (ho.mem_nhds hev)
  refine ⟨f, fun z ↦ ?_, he⟩
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝[≠] z) (fun w ↦ ‖g w - g z‖) := by
    refine ⟨B z + 1 + ‖g z‖, Filter.eventually_map.mpr ?_⟩
    have hB : ∀ᶠ w in 𝓝 z, B w < B z + 1 :=
      (hc.continuousAt (x := z)).eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [hB.filter_mono nhdsWithin_le_nhds,
      hb.filter_mono (nhdsNE_le_cofinite z)] with w hw hwb
    exact norm_sub_le_of_le (hwb.trans hw.le) le_rfl
  have ht := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    (hd.filter_mono (nhdsNE_le_cofinite z)) hbd
  have hfc : ContinuousAt f z := by
    rw [← continuousWithinAt_compl_self]
    exact ht.congr' (hef.filter_mono (nhdsNE_le_cofinite z)).symm
  exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (hd'.filter_mono (nhdsNE_le_cofinite z)) hfc).differentiableAt

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
