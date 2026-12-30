module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.FixedMarkedCyclicPlaceFiber
public import Nyll.AnabelianGeometry.KummerTheory.SplitNativeCyclicLabelMatching

/-! # Fixed cover charts on the original marked place fiber -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

universe v

/-- Extract the root-coordinate matching from one actual native place witness.
Its original normalization data use the very same place equivalence. -/
theorem exists_nativeCyclicFiberMatching_with_fixed_place
    {k : Type} [Field k] [IsAlgClosed k]
    {U₁ U₂ : Scheme} [IsIntegral U₁] [IsIntegral U₂]
    [IsNormalIntegral U₁] [IsNormalIntegral U₂]
    [IsLocallyNoetherian U₁] [IsLocallyNoetherian U₂]
    [Algebra k U₁.functionField] [Algebra k U₂.functionField]
    [IsCurveOver k U₁.functionField] [IsCurveOver k U₂.functionField]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    [Algebra U₁.functionField Ω₁] [Algebra U₂.functionField Ω₂]
    {W₁ : FiniteEtale U₁} {W₂ : FiniteEtale U₂}
    {x₁ : (fiber (U₁.genericExtensionMorphism Ω₁)).obj W₁}
    {x₂ : (fiber (U₂.genericExtensionMorphism Ω₂)).obj W₂}
    {P₁ P₂ : Type v} [Group P₁] [Group P₂]
    {m₁ : π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) →* P₁}
    {m₂ : π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) →* P₂}
    (n : ℕ)
    {χ₁ : π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) → rootsOfUnity n k}
    {χ₂ : π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) → rootsOfUnity n k}
    {e : P₁ ≃* P₂} {a : rootsOfUnity n k ≃* rootsOfUnity n k}
    {v₁ : Place k U₁.functionField} {v₂ : Place k U₂.functionField}
    [Algebra v₁.toValuationSubring Ω₁] [Algebra v₂.toValuationSubring Ω₂]
    [IsScalarTower v₁.toValuationSubring U₁.functionField Ω₁]
    [IsScalarTower v₂.toValuationSubring U₂.functionField Ω₂]
    {Q₁ : Ideal (integralClosure v₁.toValuationSubring Ω₁)}
    {Q₂ : Ideal (integralClosure v₂.toValuationSubring Ω₂)} {d : P₂}
    (hPlace : MarkedPointedCoverPlaceFiberCorrespondence Ω₁ Ω₂ W₁ W₂ (rootsOfUnity n k)
      x₁ x₂ m₁ m₂ χ₁ χ₂ e a v₁ v₂ Q₁ Q₂ d)
    (g₁ : IsGalois W₁) (g₂ : IsGalois W₂)
    (v : ℕ) (ha : ∀ z, a z = z ^ v) :
    let : IsGalois W₁ := g₁
    let : IsGalois W₂ := g₂
    let : IsIntegral W₁.left := isIntegral_left_of_isConnected_finiteEtale W₁
    let : IsIntegral W₂.left := isIntegral_left_of_isConnected_finiteEtale W₂
    let F₁ := U₁.functionField
    let F₂ := U₂.functionField
    let L₁ := W₁.left.functionField
    let L₂ := W₂.left.functionField
    let : Algebra F₁ L₁ := finiteEtaleFunctionFieldAlgebra W₁
    let : Algebra F₂ L₂ := finiteEtaleFunctionFieldAlgebra W₂
    let : Algebra k L₁ := ((algebraMap F₁ L₁).comp (algebraMap k F₁)).toAlgebra
    let : Algebra k L₂ := ((algebraMap F₂ L₂).comp (algebraMap k F₂)).toAlgebra
    let : IsScalarTower k F₁ L₁ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower k F₂ L₂ := IsScalarTower.of_algebraMap_eq' rfl
    let : FiniteDimensional F₁ L₁ := finiteDimensional_functionField_of_finiteEtale_isConnected W₁
    let : FiniteDimensional F₂ L₂ := finiteDimensional_functionField_of_finiteEtale_isConnected W₂
    let : _root_.IsGalois F₁ L₁ := isGalois_functionField_of_isGalois_finiteEtale W₁ g₁
    let : _root_.IsGalois F₂ L₂ := isGalois_functionField_of_isGalois_finiteEtale W₂ g₂
    let q₁ := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
      (U₁.genericExtensionMorphism Ω₁) W₁ g₁ x₁
    let q₂ := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
      (U₂.genericExtensionMorphism Ω₂) W₂ g₂ x₂
    ∀ (C₁ : RatFunc k ≃ₐ[k] L₁) (C₂ : RatFunc k ≃ₐ[k] L₂),
      (∀ γ, C₁.symm (q₁ γ (C₁ RatFunc.X)) =
        algebraMap k (RatFunc k) (χ₁ γ).val * RatFunc.X) →
      (∀ γ, C₂.symm (q₂ γ (C₂ RatFunc.X)) =
        algebraMap k (RatFunc k) (χ₂ γ).val * RatFunc.X) →
      ∃ M : CyclicNativeFiberMatching n v (C₁ RatFunc.X) (C₂ RatFunc.X) v₁ v₂,
        MarkedPointedCoverPlaceFiberWithFixedMatching Ω₁ Ω₂ W₁ W₂ (rootsOfUnity n k)
          x₁ x₂ m₁ m₂ χ₁ χ₂ e a v₁ v₂ Q₁ Q₂ d M.placeMatching := by
  intro gal₁ gal₂ int₁ int₂ F₁ F₂ L₁ L₂ alg₁ alg₂ const₁ const₂ tower₁ tower₂ fin₁ fin₂
    fldGal₁ fldGal₂ q₁ q₂ C₁ C₂ hRoot₁ hRoot₂
  obtain ⟨hW₁, hW₂, D₁, D₂, ρ₁, ρ₂, μ, hρ₁, hρ₂, hD₁, hD₂, hr, hμ,
    P₁', P₂', hP₁, hP₂, t, ht, htμ⟩ := hPlace
  have hComp₁ (γ : π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁)) : D₁ (q₁ γ) = χ₁ γ :=
    (congrArg D₁ (DFunLike.congr_fun hρ₁ γ).symm).trans (hD₁ γ)
  have hComp₂ (γ : π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂)) : D₂ (q₂ γ) = χ₂ γ :=
    (congrArg D₂ (DFunLike.congr_fun hρ₂ γ).symm).trans (hD₂ γ)
  have hq₁ : Function.Surjective q₁ :=
    finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_surjective
      (U₁.genericExtensionMorphism Ω₁) W₁ g₁ x₁
  have hq₂ : Function.Surjective q₂ :=
    finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_surjective
      (U₂.genericExtensionMorphism Ω₂) W₂ g₂ x₂
  let M := CyclicNativeFiberMatching.ofPointedQuotients n v C₁ C₂ v₁ v₂ q₁ q₂ hq₁ hq₂
    D₁ D₂ χ₁ χ₂ hComp₁ hComp₂ hRoot₁ hRoot₂ μ t (fun δ => (hμ δ).trans (ha _)) htμ
  exact ⟨M, hW₁, hW₂, D₁, D₂, ρ₁, ρ₂, μ, hρ₁, hρ₂, hD₁, hD₂, hr, hμ,
    P₁', P₂', hP₁, hP₂, t, ht, htμ, HEq.rfl⟩

end AnabelianGeometry.KummerTheory
