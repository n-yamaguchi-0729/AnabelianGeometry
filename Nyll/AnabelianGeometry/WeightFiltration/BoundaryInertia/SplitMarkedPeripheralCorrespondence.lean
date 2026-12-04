module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedMetabelianBoundaryCommonUnit
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedDecompositionCorrespondence

/-!
# Peripheral correspondence for split genus-zero configurations

The same conjugator preserves the original inertia and decomposition
images at each matched cusp. A single primary unit gives the restriction
of the marked map on the actual metabelian inertia parameters.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

/-- Peripheral preservation and the common inertia unit for the original
marked arithmetic metabelian isomorphism between split configurations. -/
theorem bare_rationalConfiguration_markedPeripheral_correspondence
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
    let E := rationalConfigurationMarkedGeometricEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
    let E₁ := geometricProPMetabelianKernelEquiv k κ (rationalConfigurationOpen s : Scheme)
      ((rationalConfigurationOpen s).ι ≫ π k 1)
      ((originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω₁) ell
    let E₂ := geometricProPMetabelianKernelEquiv k κ (rationalConfigurationOpen t : Scheme)
      ((rationalConfigurationOpen t).ι ≫ π k 1)
      ((originalFieldGeometricScheme k κ t).genericExtensionMorphism Ω₂) ell
    let ι₁ := (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom.ker.subtype.comp
      E₁.toMonoidHom
    let ι₂ := (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom.ker.subtype.comp
      E₂.toMonoidHom
    let qout₁ := arithmeticProPMetabelianMk ell (rationalConfigurationArithmeticProjection k κ s Ω₁)
    let qout₂ := arithmeticProPMetabelianMk ell (rationalConfigurationArithmeticProjection k κ t Ω₂)
    ∃ τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
          (projectiveLineRatFuncModel κ).openBoundaryPlaces
            (rationalConfigurationBaseChangeChart k κ t),
      ∃ e : Multiplicative ℤ_[ell] ≃ₜ* R, ∃ u : ℤ_[ell]ˣ, ∀ v,
        ∃ d : MaxSolvQuot (rationalConfigurationProPGroup k κ t Ω₂ ell) 2,
          let J₁ := rationalConfigurationMetabelianInertia k κ s Ω₁ ell v
          let J₂ := rationalConfigurationMetabelianInertia k κ t Ω₂ ell (τ v)
          let D₁ := (rationalConfigurationChosenDecomposition k κ s Ω₁ v).map qout₁.toMonoidHom
          let D₂ := (rationalConfigurationChosenDecomposition k κ t Ω₂ (τ v)).map qout₂.toMonoidHom
          ((J₁.map E.toMonoidHom).map (MulAut.conj d).toMonoidHom = J₂) ∧
          (((J₁.map ι₁).map Φ.toMonoidHom).map (MulAut.conj (ι₂ d)).toMonoidHom = J₂.map ι₂) ∧
          ((D₁.map Φ.toMonoidHom).map (MulAut.conj (ι₂ d)).toMonoidHom = D₂) ∧
          ∀ a : ℤ_[ell],
            let b := (rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω₁ ell v).val
            let c := (rationalConfigurationMetabelianBoundaryParameter k κ t ht Ω₂ ell (τ v)).val
            d * E (b (e (Multiplicative.ofAdd a))) * d⁻¹ =
              c (e (Multiplicative.ofAdd ((u : ℤ_[ell]) * a))) := by
  intro R E E₁ E₂ ι₁ ι₂ qout₁ qout₂
  obtain ⟨τ, e, u, hu⟩ := bare_rationalConfiguration_markedMetabelianBoundary_common_unit
    k κ s t hs ht Ω₁ Ω₂ ell Φ hΦ
  refine ⟨τ, e, u, ?_⟩
  intro v
  obtain ⟨d, hd, hscale⟩ := hu v
  refine ⟨d, ?_⟩
  intro J₁ J₂ D₁ D₂
  obtain ⟨hIarith, hD⟩ := rationalConfigurationMetabelianDecomposition_map_of_inertia
    k κ s t hs ht Ω₁ Ω₂ ell Φ hΦ v (τ v) d hd
  exact ⟨hd, hIarith, hD, hscale⟩

end AnabelianGeometry.WeightFiltration
