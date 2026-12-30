/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverSchemeIsomorphism
public import Nyll.EtaleFundamentalGroups.Inertia.PointedSchemeGenericClosure

/-! # Full first decomposition transport along an arbitrary scheme path -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale TopologicalSpace

namespace EtaleFundamentalGroups.Inertia

variable {U₁ U₂ : Scheme.{0}} [IsIntegral U₁] [IsIntegral U₂] (u : U₁ ≅ U₂)

local notation "F₁" => U₁.functionField
local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "η₁" => U₁.genericExtensionMorphism Ω₁
local notation "η₂" => U₂.genericExtensionMorphism Ω₂

open ProCGroups.Abelian

variable {X₁ X₂ : Scheme.{0}} [IsNormalIntegral U₁] [IsNormalIntegral U₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  (v : X₁ ≅ X₂) (hu : u.hom ≫ j₂ = j₁ ≫ v.hom)
  {Γ₁ Γ₂ : Type} [Group Γ₁] [Group Γ₂] [TopologicalSpace Γ₁] [TopologicalSpace Γ₂]
  (π₁ : π₁ᵉᵗ(U₁.genericExtensionMorphism (SeparableClosure U₁.functionField)) →ₜ* Γ₁)
  (π₂ : π₁ᵉᵗ(U₂.genericExtensionMorphism (SeparableClosure U₂.functionField)) →ₜ* Γ₂)

local notation "P₁" => ArithmeticFirstQuotient π₁.toMonoidHom.ker
local notation "P₂" => ArithmeticFirstQuotient π₂.toMonoidHom.ker

include hu in
/-- The original scheme point is retained for every choice of generic
path. In particular a closed decomposition image has closed center. -/
theorem exists_pointedScheme_firstDecomposition
    (s : fiber (η₁ ≫ u.hom) ≅ fiber η₂) (e : P₁ ≃* P₂)
    (he : ∀ g, e (arithmeticFirstMk π₁.toMonoidHom.ker g) =
      arithmeticFirstMk π₂.toMonoidHom.ker (continuousConjAut s (fundamentalGroupHom u.hom η₁ g)))
    (x : FirstCoverNormalizationPoint j₁ Ω₁ π₁) :
    ∃ y : FirstCoverNormalizationPoint j₂ Ω₂ π₂,
      firstCoverNormalizationBase j₂ Ω₂ π₂ y = v.hom (firstCoverNormalizationBase j₁ Ω₁ π₁ x) ∧
      (MulAction.stabilizer P₁ x).map e.toMonoidHom = MulAction.stabilizer P₂ y := by
  obtain ⟨Φ, a, ha, hsource, h⟩ := exists_pointedScheme_nativeClosure u s
  have hfirst (σ : Gal(Ω₁/F₁)) :
      e (firstNormalizationGaloisMap Ω₁ π₁ σ) =
        firstNormalizationGaloisMap Ω₂ π₂ (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ) :=
    (he (absoluteGenericGaloisToFundamentalGroup U₁ Ω₁ σ)).trans
      (congrArg (arithmeticFirstMk π₂.toMonoidHom.ker) (h σ))
  exact ⟨firstCoverSchemeIsoEquiv j₁ j₂ u v hu Φ hsource a ha π₁ π₂ e hfirst x,
    firstCoverSchemeIsoEquiv_base j₁ j₂ u v hu Φ hsource a ha π₁ π₂ e hfirst x,
    firstCoverSchemeIsoEquiv_decomposition j₁ j₂ u v hu Φ hsource a ha π₁ π₂ e hfirst x⟩

end EtaleFundamentalGroups.Inertia
