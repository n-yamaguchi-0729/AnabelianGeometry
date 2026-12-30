module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryRangeByRetainedComparison
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteModelPrimaryScalarTransport
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedMetabelianBoundaryCommonUnit
public import Nyll.AnabelianGeometry.WeightFiltration.SplitPrimaryCharacterLift

/-! # Transport of the chosen primary unit to the normalized finite model -/

public section

noncomputable section

open AlgebraicGeometry.ProjSpace EtaleFundamentalGroups.Inertia
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

private theorem transport_primary_scalar_at_matching_places
    {P Q A B Γ Δ R V W V₀ W₀ : Type*} [CommMonoid R]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [Group Γ] [TopologicalSpace Γ] [Group Δ]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (H : Subgroup Γ)
    (a : A →* Δ) (b : B →* Δ) (i : Δ →* Γ) (hi : Function.Injective i)
    (S : MarkedModelPreimage p a H i) (T : MarkedModelPreimage q b H i)
    (Φ : OverQuotientEquiv p.toMonoidHom q.toMonoidHom)
    (τ₀ : V₀ ≃ W₀) (τ : V ≃ W) (ρ : V₀ ≃ V) (η : W₀ ≃ W)
    (hτ : ∀ v, η (τ₀ v) = τ (ρ v)) (u v₁ v₂ : Rˣ)
    (s : V → R → a.ker) (t : W → R → b.ker)
    (s₀ : V₀ → R → TopologicalAbelianization p.toMonoidHom.ker)
    (t₀ : W₀ → R → TopologicalAbelianization q.toMonoidHom.ker) :
    let α := kernelContinuousMulEquiv Φ.val p.toMonoidHom q.toMonoidHom Φ.property
    let S' := S.geometricKernelEquiv p a H i hi
    let T' := T.geometricKernelEquiv q b H i hi
    (∀ v z, TopologicalAbelianization.mk _ (S' (s (ρ v) z)) = s₀ v (v₁.val * z)) →
    (∀ w z, TopologicalAbelianization.mk _ (T' (t (η w) z)) = t₀ w (v₂.val * z)) →
    (∀ v z, TopologicalAbelianization.congr α (s₀ v z) = t₀ (τ₀ v) (u.val * z)) →
    let β := Φ.transportThroughMarkedModels p q H a b i hi S T
    let βK := kernelContinuousMulEquiv β.val a b β.property
    ∀ v z, TopologicalAbelianization.mk _ (βK (s v z)) =
      TopologicalAbelianization.mk _ (t (τ v) ((v₂⁻¹ * u * v₁).val * z)) := by
  intro α S' T' hs ht h β βK v z
  let s' (v : V) (z : R) := TopologicalAbelianization.mk _ (s v z)
  let t' (w : W) (z : R) := TopologicalAbelianization.mk _ (t w z)
  let f (v : V) := s₀ (ρ.symm v)
  let g (w : W) := t₀ (η.symm w)
  have hs' v z : TopologicalAbelianization.congr S' (s' v z) = f v (v₁.val * z) := by
    obtain ⟨w, rfl⟩ := ρ.surjective v
    simp only [s', f, Equiv.symm_apply_apply, TopologicalAbelianization.congr_apply_mk]
    exact hs w z
  have ht' w z : TopologicalAbelianization.congr T' (t' w z) = g w (v₂.val * z) := by
    obtain ⟨v, rfl⟩ := η.surjective w
    simp only [t', g, Equiv.symm_apply_apply, TopologicalAbelianization.congr_apply_mk]
    exact ht v z
  have h' v z : TopologicalAbelianization.congr α (f v z) = g (τ v) (u.val * z) := by
    obtain ⟨w, rfl⟩ := ρ.surjective v
    simpa only [f, g, ← hτ w, Equiv.symm_apply_apply] using h w z
  exact (TopologicalAbelianization.congr_apply_mk βK (s v z)).symm.trans
    (markedModelPreimage_transport_primary_scalar p q H a b i hi S T Φ τ s' t' f g
      u v₁ v₂ hs' ht' h' v z)

/-- Two finite-model inclusions with their actual arithmetic corrections
carry the original primary scalar to the selected normalized boundary. -/
theorem rationalConfiguration_transport_selected_primary_scalar
    (L κ : Type) [Field L] [CharZero L] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra L κ] [Infinite L] [IsAlgClosure L κ]
    (s t : Finset (Projectivization L (L × L))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω Λ : Type) [Field Ω] [Field Λ] [IsAlgClosed Ω] [IsAlgClosed Λ]
    [Algebra (originalFieldGeometricScheme L κ s).functionField Ω]
    [Algebra (originalFieldGeometricScheme L κ t).functionField Λ]
    [IsAlgClosure (originalFieldGeometricScheme L κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme L κ t).functionField Λ]
    (ell : ℕ) [Fact ell.Prime]
    {P Q Γ V₀ W₀ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group Γ] [TopologicalSpace Γ]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (H : Subgroup Γ)
    (i : Gal(κ/L) →* Γ) (hi : Function.Injective i)
    (Φ : OverQuotientEquiv p.toMonoidHom q.toMonoidHom) :
    let a := (rationalConfigurationRetainedProjection L κ s Ω ell).toMonoidHom
    let b := (rationalConfigurationRetainedProjection L κ t Λ ell).toMonoidHom
    let E := rationalConfigurationRetainedKernelEquiv L κ s Ω ell
    let F := rationalConfigurationRetainedKernelEquiv L κ t Λ ell
    let Z := (primeToRootsSystem κ κ).inverseLimit ⧸
      proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit
    let M := projectiveLineRatFuncModel κ
    let V := M.openBoundaryPlaces (rationalConfigurationBaseChangeChart L κ s)
    let W := M.openBoundaryPlaces (rationalConfigurationBaseChangeChart L κ t)
    ∀ (S : MarkedModelPreimage p a H i) (T : MarkedModelPreimage q b H i)
      (τ₀ : V₀ ≃ W₀) (τ : V ≃ W) (ρ : V₀ ≃ V) (η : W₀ ≃ W)
      (_hτ : ∀ v, η (τ₀ v) = τ (ρ v)) (e : Multiplicative ℤ_[ell] ≃ₜ* Z)
      (u v₁ v₂ : ℤ_[ell]ˣ)
      (f₀ : V₀ → ℤ_[ell] → TopologicalAbelianization p.toMonoidHom.ker)
      (g₀ : W₀ → ℤ_[ell] → TopologicalAbelianization q.toMonoidHom.ker),
    let f := fun v : V => (rationalConfigurationMetabelianBoundaryParameter L κ s hs Ω ell v).val
    let g := fun w : W => (rationalConfigurationMetabelianBoundaryParameter L κ t ht Λ ell w).val
    let α := kernelContinuousMulEquiv Φ.val p.toMonoidHom q.toMonoidHom Φ.property
    (∀ v z, TopologicalAbelianization.mk _ (S.geometricKernelEquiv p a H i hi
        (E (f (ρ v) (e (Multiplicative.ofAdd z))))) = f₀ v (v₁.val * z)) →
    (∀ w z, TopologicalAbelianization.mk _ (T.geometricKernelEquiv q b H i hi
        (F (g (η w) (e (Multiplicative.ofAdd z))))) = g₀ w (v₂.val * z)) →
    (∀ v z, TopologicalAbelianization.congr α (f₀ v z) = g₀ (τ₀ v) (u.val * z)) →
    let β := Φ.transportThroughMarkedModels p q H a b i hi S T
    ∀ v z, rationalConfigurationMarkedPrimaryEquiv L κ s t Ω Λ ell β.val β.property
        (rationalConfigurationPrimaryBoundaryHom L κ s Ω ell v (e (Multiplicative.ofAdd z))) =
      rationalConfigurationPrimaryBoundaryHom L κ t Λ ell (τ v)
        (e (Multiplicative.ofAdd ((v₂⁻¹ * u * v₁).val * z))) := by
  intro a b E F Z M V W S T τ₀ τ ρ η hτ e u v₁ v₂ f₀ g₀ f g α hf hg h₀ β v z
  let sK : V → ℤ_[ell] → a.ker := fun v z => E (f v (e (Multiplicative.ofAdd z)))
  let tK : W → ℤ_[ell] → b.ker := fun w z => F (g w (e (Multiplicative.ofAdd z)))
  have hk := transport_primary_scalar_at_matching_places p q H a b i hi S T Φ
    τ₀ τ ρ η hτ u v₁ v₂ sK tK f₀ g₀ hf hg h₀ v z
  let x := f v (e (Multiplicative.ofAdd z))
  let y := g (τ v) (e (Multiplicative.ofAdd ((v₂⁻¹ * u * v₁).val * z)))
  let φ := rationalConfigurationMarkedPrimaryEquiv L κ s t Ω Λ ell β.val β.property
  have h := (metabelianPrimaryKernelComparison_apply_iff a b E F β x y).mpr hk
  have hx := (rationalConfigurationMetabelianBoundaryParameter L κ s hs Ω ell v).property.2.1
    (e (Multiplicative.ofAdd z))
  have hy := (rationalConfigurationMetabelianBoundaryParameter L κ t ht Λ ell (τ v)).property.2.1
    (e (Multiplicative.ofAdd ((v₂⁻¹ * u * v₁).val * z)))
  exact (congrArg φ hx).symm.trans (h.trans hy)

end AnabelianGeometry.WeightFiltration
