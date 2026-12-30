module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedMetabelianBoundaryCommonUnit
public import Nyll.AnabelianGeometry.WeightFiltration.SplitPrimaryCharacterLift

/-! # Common boundary parameters in the actual split arithmetic groups -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.WeightFiltration

private theorem inverse_conjugator_image {G H : Type*} [Group G] [Group H]
    (m : G →* H) (d x y : G) (h : d * x * d⁻¹ = y) :
    m x = m d⁻¹ * m y * (m d⁻¹)⁻¹ := by
  rw [← h, map_mul, map_mul, map_inv, inv_inv]
  group

/-- The split correspondence on geometric parameters gives the same common
unit and conjugation after embedding in the original split marked groups. -/
theorem bare_rationalConfiguration_arithmeticBoundary_common_unit
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ ell γ) :
    let R := (primeToRootsSystem κ κ).inverseLimit ⧸
      proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit
    let r := rationalConfigurationRetainedProjection k κ t Ω₂ ell
    let E₁ := rationalConfigurationRetainedKernelEquiv k κ s Ω₁ ell
    let E₂ := rationalConfigurationRetainedKernelEquiv k κ t Ω₂ ell
    ∃ τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
          (projectiveLineRatFuncModel κ).openBoundaryPlaces
            (rationalConfigurationBaseChangeChart k κ t),
      ∃ e : Multiplicative ℤ_[ell] ≃ₜ* R, ∃ u : ℤ_[ell]ˣ,
        ∀ v, ∃ d, r d = 1 ∧ ∀ a : ℤ_[ell],
          let b := (rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω₁ ell v).val
          let c := (rationalConfigurationMetabelianBoundaryParameter k κ t ht Ω₂ ell (τ v)).val
          Φ (E₁ (b (e (Multiplicative.ofAdd a)))).val =
            d * (E₂ (c (e (Multiplicative.ofAdd (u.val * a))))).val * d⁻¹ := by
  intro R r E₁ E₂
  obtain ⟨τ, e, u, hu⟩ := bare_rationalConfiguration_markedMetabelianBoundary_common_unit
    k κ s t hs ht Ω₁ Ω₂ ell Φ hΦ
  refine ⟨τ, e, u, ?_⟩
  intro v
  obtain ⟨d, _, hd⟩ := hu v
  refine ⟨(E₂ d⁻¹).val, (E₂ d⁻¹).property, ?_⟩
  intro a b c
  let E := rationalConfigurationMarkedGeometricEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
  let x := b (e (Multiplicative.ofAdd a))
  let y := c (e (Multiplicative.ofAdd (u.val * a)))
  have hdx : d * E x * d⁻¹ = y := hd a
  let ι := r.toMonoidHom.ker.subtype.comp E₂.toMonoidHom
  let K := kernelContinuousMulEquiv Φ
    (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom r.toMonoidHom hΦ
  have hkernel : ι (E x) = Φ (E₁ x).val := by
    change (E₂ (E₂.symm (K (E₁ x)))).val = (K (E₁ x)).val
    exact congrArg Subtype.val (E₂.apply_symm_apply _)
  exact hkernel.symm.trans (inverse_conjugator_image ι d (E x) y hdx)

end AnabelianGeometry.WeightFiltration
