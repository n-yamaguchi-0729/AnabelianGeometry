module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.CyclicCoverNativeFirstComparison

/-! # The original marked first quotient of two specified cyclic covers -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace EtaleFundamentalGroups

local instance compactPointedCoverFirstKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : P →ₜ* Γ) :
    CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

universe u v

/-- The comparison of the two original marked cyclic characters induces the
marked isomorphism of the actual pointed first arithmetic quotients. Each
identified extending place uses the ambient subgroup image from its own
actual pointed inertia or decomposition intersection. -/
theorem exists_originalPointedCyclicArithmeticFirstComparison
    {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    {U₁ U₂ : Scheme.{u}} [ConnectedSpace U₁] [ConnectedSpace U₂]
    (f₁ : U₁ ⟶ Spec (.of k)) (f₂ : U₂ ⟶ Spec (.of k))
    (W₁ : FiniteEtale U₁) (W₂ : FiniteEtale U₂) [IsConnected W₁] [IsConnected W₂]
    {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (x₁ : Spec (.of Ω₁) ⟶ W₁.left) (x₂ : Spec (.of Ω₂) ⟶ W₂.left)
    (y₁ : Spec (.of Ω₁) ⟶ U₁) (y₂ : Spec (.of Ω₂) ⟶ U₂)
    (hx₁ : x₁ ≫ W₁.hom = y₁) (hx₂ : x₂ ≫ W₂.hom = y₂)
    (p : ℕ) [Fact p.Prime] {A : Type v} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A] :
    let π₁ := arithmeticFundamentalGroupHom k κ f₁ y₁
    let π₂ := arithmeticFundamentalGroupHom k κ f₂ y₂
    let m₁ := arithmeticProPMetabelianMk p π₁
    let m₂ := arithmeticProPMetabelianMk p π₂
    ∀ (χ₁ : ArithmeticProPMetabelianQuotient p π₁ →ₜ* A)
      (χ₂ : ArithmeticProPMetabelianQuotient p π₂ →ₜ* A)
      (Φ : ArithmeticProPMetabelianQuotient p π₁ ≃ₜ* ArithmeticProPMetabelianQuotient p π₂)
      (a : A ≃* A),
      (∀ g, χ₂ (Φ g) = a (χ₁ g)) →
      (∀ g, arithmeticProPMetabelianProjection p π₂ (Φ g) =
        arithmeticProPMetabelianProjection p π₁ g) →
      ∀ (t₁ : Torsor A ((fiber y₁).obj W₁)) (t₂ : Torsor A ((fiber y₂).obj W₂)),
      (∀ γ z, γ • z = t₁.toMulAction.toSMul.smul (χ₁ (m₁ γ)) z) →
      (∀ γ z, γ • z = t₂.toMulAction.toSMul.smul (χ₂ (m₂ γ)) z) →
      let i₁ := (pointedFundamentalGroupHom W₁.hom x₁ y₁ hx₁).toMonoidHom
      let i₂ := (pointedFundamentalGroupHom W₂.hom x₂ y₂ hx₂).toMonoidHom
      let q₁ := arithmeticFundamentalGroupHom k κ (W₁.hom ≫ f₁) x₁
      let q₂ := arithmeticFundamentalGroupHom k κ (W₂.hom ≫ f₂) x₂
      CyclicCoverFirstComparison p π₁ π₂ Φ q₁ q₂ i₁ i₂ := by
  intro π₁ π₂ m₁ m₂ χ₁ χ₂ Φ a hχ hΦ t₁ t₂ hact₁ hact₂ i₁ i₂ q₁ q₂
  obtain ⟨E₁, hi₁, hlabel₁⟩ := exists_pointedRetainedCyclicCoverGroup_equiv_over_base
    (k := k) (κ := κ) W₁ f₁ x₁ y₁ hx₁ p χ₁ t₁ hact₁
  obtain ⟨E₂, hi₂, hlabel₂⟩ := exists_pointedRetainedCyclicCoverGroup_equiv_over_base
    (k := k) (κ := κ) W₂ f₂ x₂ y₂ hx₂ p χ₂ t₂ hact₂
  exact exists_cyclicCoverFirstComparison_of_inclusions
    p π₁ π₂ χ₁ χ₂ Φ a hχ hΦ q₁ q₂ E₁ E₂ hlabel₁ hlabel₂ i₁ i₂ hi₁ hi₂

end EtaleFundamentalGroups
