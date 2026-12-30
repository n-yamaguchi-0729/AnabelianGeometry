module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalFiniteModelCommonUnit
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedPeripheralInertiaFromParameters

/-! # Transport the split inertia correspondence to the original geometric groups -/

public section

noncomputable section

open AlgebraicGeometry.ProjSpace EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- The split comparison matches the inertia subgroups of the underlying
marked curves, after labeling their two boundaries in their finite models. -/
theorem markedModelPreimage_original_inertiaCorrespondence
    (E κ : Type) [Field E] [CharZero E] [Field.FG E]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra E κ] [IsAlgClosure E κ]
    (s t : Finset (Projectivization E (E × E))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme E κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme E κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme E κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme E κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime]
    {P Q Γ G K V₀ W₀ : Type*} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    [Group Γ] [TopologicalSpace Γ] [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (H : Subgroup Γ)
    (i : Gal(κ/E) →* Γ) (hi : Function.Injective i)
    (Φ : OverQuotientEquiv p.toMonoidHom q.toMonoidHom)
    (r₁ : G ≃ₜ* p.toMonoidHom.ker) (r₂ : K ≃ₜ* q.toMonoidHom.ker) :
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
      (lab₁ : V₀ ≃ V) (lab₂ : W₀ ≃ W) (f₀ : V₀ → R → G) (g₀ : W₀ → R → K)
      (J₁ : V₀ → Subgroup G) (J₂ : W₀ → Subgroup K)
      (c₁ : P) (c₂ : Q) (δ₁ δ₂ : Gal(κ/E)) (_hc₁ : p c₁ = i δ₁) (_hc₂ : q c₂ = i δ₂),
      (∀ v x, x ∈ J₁ v ↔ ∃ z, f₀ v z = x) →
      (∀ w x, x ∈ J₂ w ↔ ∃ z, g₀ w z = x) →
      (∀ v z, (S.equiv (f (lab₁ v) z)).val = c₁ * (r₁ (f₀ v z)).val * c₁⁻¹) →
      (∀ w z, (T.equiv (g (lab₂ w) z)).val = c₂ * (r₂ (g₀ w z)).val * c₂⁻¹) →
      let Ψ := (r₁.trans (kernelContinuousMulEquiv Φ.val p.toMonoidHom
        q.toMonoidHom Φ.property)).trans r₂.symm
      ∃ τ : V₀ ≃ W₀, ∀ v, ∃ d : K,
        ((J₁ v).map Ψ.toMonoidHom).map (MulAut.conj d).toMonoidHom = J₂ (τ v) := by
  intro R V W a b E₁ E₂ f g S T lab₁ lab₂ f₀ g₀ J₁ J₂ c₁ c₂ δ₁ δ₂ hc₁ hc₂ hJ₁ hJ₂ hf hg Ψ
  let F := fun v : V => fun z : R => (r₁ (f₀ (lab₁.symm v) z)).val
  let G' := fun w : W => fun z : R => (r₂ (g₀ (lab₂.symm w) z)).val
  have hf' (v : V) (z : R) : (S.equiv (f v z)).val = c₁ * F v z * c₁⁻¹ := by
    have h := hf (lab₁.symm v) z
    rw [lab₁.apply_symm_apply] at h
    exact h
  have hg' (w : W) (z : R) : (T.equiv (g w z)).val = c₂ * G' w z * c₂⁻¹ := by
    have h := hg (lab₂.symm w) z
    rw [lab₂.apply_symm_apply] at h
    exact h
  obtain ⟨τ, e, u, hu⟩ := markedModelPreimage_split_boundary_common_unit
    E κ s t hs ht Ω₁ Ω₂ ell p q H i hi Φ S T F G' c₁ c₂ δ₁ δ₂ hc₁ hc₂ hf' hg'
  let τ' := lab₁.trans (τ.trans lab₂.symm)
  refine ⟨τ', ?_⟩
  intro v
  obtain ⟨d, hd, h⟩ := hu (lab₁ v)
  refine markedKernel_inertiaMap_of_padicParameter p.toMonoidHom q.toMonoidHom Φ.val
    Φ.property r₁ r₂ (f₀ v) (g₀ (τ' v)) (J₁ v) (J₂ (τ' v))
    (hJ₁ v) (hJ₂ (τ' v)) ell e.toEquiv u d hd ?_
  intro z
  have hz := h z
  change Φ.val (r₁ (f₀ (lab₁.symm (lab₁ v)) (e (Multiplicative.ofAdd z)))).val =
      d * (r₂ (g₀ (τ' v) (e (Multiplicative.ofAdd (u.val * z))))).val * d⁻¹ at hz
  rw [lab₁.symm_apply_apply] at hz
  exact hz

end AnabelianGeometry.WeightFiltration
