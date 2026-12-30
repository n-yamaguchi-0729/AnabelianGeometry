/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.WeilDifferentialRankOne
public import Mathlib.Tactic.Linarith

/-! The residue pairing identifies the index of specialty with a space of sections. -/

@[expose] public section

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.IndexOfSpecialtyEllSubRankOneMax

noncomputable section

open _root_.AlgebraicCurve
open AlgebraicCurves.Cohomology.RiemannRoch.Proofs.WeilDifferentialRankOne

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem residuePairing_surjective_of_rankOne_max [HasPrincipalDivisors K F]
    (hRankOne : WeilDifferentialRankOne K F)
    {W : Divisor K F} {φ : Module.Dual K (adeleSpace K F)}
    (hφ : φ ∈ omegaSpace W) (hφ0 : φ ≠ 0)
    (hWmax : ∀ E : Divisor K F, φ ∈ omegaSpace E → E ≤ W) (D : Divisor K F) :
    Function.Surjective (residuePairing K F W D hφ) := by
  intro μ
  by_cases hμ : μ = 0
  · exact ⟨0, (map_zero _).trans hμ.symm⟩
  obtain ⟨f, hf, -⟩ := hRankOne (omegaSpace_le_weilDifferentialModule W hφ) hφ0
    (omegaSpace_le_weilDifferentialModule D μ.property)
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, weilSmul_zero_left] at hf
    exact hμ (Subtype.ext hf)
  obtain ⟨Q, hQ, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) f⁻¹ (inv_ne_zero hf0)
  have hμQ := weilSmul_mem_omegaSpace_add (inv_ne_zero hf0) hQ μ.property
  rw [hf, ← LinearMap.comp_apply, ← weilSmul_mul, mul_inv_cancel₀ hf0, weilSmul_one,
    LinearMap.id_apply] at hμQ
  have hDW := hWmax (D + Q) hμQ
  have hfL : f ∈ LSpace (W - D) := by
    refine mem_lSpace_iff_ord.mpr (Or.inr fun v => ?_)
    have hv := hDW v
    rw [add_apply, hQ v, v.ord_inv] at hv
    rw [sub_apply]
    omega
  exact ⟨⟨f, hfL⟩, Subtype.ext hf.symm⟩

theorem _root_.AlgebraicCurve.indexOfSpecialty_eq_ell_sub_of_rankOne_max {K F : Type*} [Field K]
  [Field F] [Algebra K F] [HasPrincipalDivisors K F]
    (hRankOne : WeilDifferentialRankOne K F)
    {W : Divisor K F} {φ : Module.Dual K ↥(adeleSpace K F)}
    (hφ : φ ∈ omegaSpace W) (hφ0 : φ ≠ 0)
    (hWmax : ∀ E : Divisor K F, φ ∈ omegaSpace E → E ≤ W) (D : Divisor K F) :
    indexOfSpecialty D = ell (W - D) := by
  rw [← finrank_omegaSpace_eq_indexOfSpecialty]
  exact (LinearEquiv.ofBijective (residuePairing K F W D hφ)
    ⟨residuePairing_injective W D hφ hφ0,
      residuePairing_surjective_of_rankOne_max hRankOne hφ hφ0 hWmax D⟩).finrank_eq.symm

end

end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.IndexOfSpecialtyEllSubRankOneMax
