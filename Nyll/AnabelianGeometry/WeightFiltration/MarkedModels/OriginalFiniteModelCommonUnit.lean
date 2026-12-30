module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitArithmeticBoundaryParameter
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitCuspidalParameterCyclotomic
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteModelPeripheralParameterTransport

/-! # The common inertia unit on original groups from the actual split models -/

public section

noncomputable section

open AlgebraicGeometry.ProjSpace EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- A marked isomorphism has a single inertia unit on the original arithmetic
parameters when their fixed finite-model comparisons have the given
geometric representative formulas. The model corrections contribute their
actual cyclotomic characters. -/
theorem markedModelPreimage_split_boundary_common_unit
    (E κ : Type) [Field E] [CharZero E] [Field.FG E]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra E κ] [IsAlgClosure E κ]
    (s t : Finset (Projectivization E (E × E))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme E κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme E κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme E κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme E κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime]
    {P Q Γ : Type*} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    [Group Γ] [TopologicalSpace Γ]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (H : Subgroup Γ)
    (i : Gal(κ/E) →* Γ) (hi : Function.Injective i)
    (Φ : OverQuotientEquiv p.toMonoidHom q.toMonoidHom) :
    let R := (primeToRootsSystem κ κ).inverseLimit ⧸
      proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit
    let V := (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart E κ s)
    let W := (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart E κ t)
    let a := (rationalConfigurationRetainedProjection E κ s Ω₁ ell).toMonoidHom
    let b := (rationalConfigurationRetainedProjection E κ t Ω₂ ell).toMonoidHom
    let E₁ := rationalConfigurationRetainedKernelEquiv E κ s Ω₁ ell
    let E₂ := rationalConfigurationRetainedKernelEquiv E κ t Ω₂ ell
    let f := fun v : V => fun z : R =>
      (E₁ ((rationalConfigurationMetabelianBoundaryParameter E κ s hs Ω₁ ell v).val z)).val
    let g := fun w : W => fun z : R =>
      (E₂ ((rationalConfigurationMetabelianBoundaryParameter E κ t ht Ω₂ ell w).val z)).val
    ∀ (S : MarkedModelPreimage p a H i) (T : MarkedModelPreimage q b H i)
      (f₀ : V → R → P) (g₀ : W → R → Q)
      (c₁ : P) (c₂ : Q) (δ₁ δ₂ : Gal(κ/E)) (_hc₁ : p c₁ = i δ₁) (_hc₂ : q c₂ = i δ₂),
      (∀ v z, (S.equiv (f v z)).val = c₁ * f₀ v z * c₁⁻¹) →
      (∀ w z, (T.equiv (g w z)).val = c₂ * g₀ w z * c₂⁻¹) →
      ∃ τ : V ≃ W, ∃ e : Multiplicative ℤ_[ell] ≃ₜ* R, ∃ u : ℤ_[ell]ˣ,
        ∀ v, ∃ d : Q, q d = 1 ∧ ∀ z : ℤ_[ell],
          Φ.val (f₀ v (e (Multiplicative.ofAdd z))) =
            d * g₀ (τ v) (e (Multiplicative.ofAdd (u.val * z))) * d⁻¹ := by
  intro R V W a b E₁ E₂ f g S T f₀ g₀ c₁ c₂ δ₁ δ₂ hc₁ hc₂ hf hg
  let β := Φ.transportThroughMarkedModels p q H a b i hi S T
  obtain ⟨τ, e, u, hu⟩ := bare_rationalConfiguration_arithmeticBoundary_common_unit
    E κ s t hs ht Ω₁ Ω₂ ell β.val β.property
  let u₁ := cyclotomicCharacter κ ell δ₁.toRingEquiv
  let u₂ := cyclotomicCharacter κ ell δ₂.toRingEquiv
  have h₁ (v : V) : ∃ γ, a γ = δ₁ ∧ ∀ z : ℤ_[ell],
      γ * f v (e (Multiplicative.ofAdd z)) * γ⁻¹ =
        f v (e (Multiplicative.ofAdd (u₁.val * z))) :=
    rationalConfiguration_cusp_parameter_cyclotomic E κ s hs Ω₁ ell v δ₁ e
  have h₂ (v : V) : ∃ γ, b γ = δ₂ ∧ ∀ z : ℤ_[ell],
      γ * g (τ v) (e (Multiplicative.ofAdd z)) * γ⁻¹ =
        g (τ v) (e (Multiplicative.ofAdd (u₂.val * z))) :=
    rationalConfiguration_cusp_parameter_cyclotomic E κ t ht Ω₂ ell (τ v) δ₂ e
  refine ⟨τ, e, u₂ * u * u₁⁻¹, ?_⟩
  exact markedModelPreimage_reflect_peripheral_common_unit p q H a b i hi S T Φ
    (fun v z => f₀ v (e (Multiplicative.ofAdd z)))
    (fun v z => g₀ (τ v) (e (Multiplicative.ofAdd z)))
    (fun v z => f v (e (Multiplicative.ofAdd z)))
    (fun v z => g (τ v) (e (Multiplicative.ofAdd z)))
    c₁ c₂ δ₁ δ₂ hc₁ hc₂ u u₁ u₂ (fun v z => hf v _) (fun v z => hg (τ v) _) h₁ h₂ hu

end AnabelianGeometry.WeightFiltration
