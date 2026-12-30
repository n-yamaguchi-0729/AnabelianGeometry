module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.FiniteStageBoundaryModels
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PointedMatchedTopBoundaryCounts
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaCofinalAssembly
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMarkedOneBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.LiteralTopPrimaryWeight
public import Nyll.AnabelianGeometry.WeightFiltration.MatchedPointedDeckActions

/-! # Intermediate boundary counts of literal compactifications -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AnabelianGeometry.WeightFiltration EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.ProC SchemeTheory

namespace EtaleFundamentalGroups.Tame

local instance matchedIntegralGalois {X : Scheme} [IsIntegral X] :
    GaloisCategory (FiniteEtale X) := by
  infer_instance

attribute [local instance] FiniteBoundaryPlaceChart.baseField FiniteBoundaryPlaceChart.lowerField
  FiniteBoundaryPlaceChart.upperField FiniteBoundaryPlaceChart.baseLower
  FiniteBoundaryPlaceChart.baseUpper FiniteBoundaryPlaceChart.fieldExtension
  FiniteBoundaryPlaceChart.scalarTower FiniteBoundaryPlaceChart.finiteExtension
  FiniteBoundaryPlaceChart.galoisExtension

-- The chart types retain the function field tower instances of both finite étale covers.
/-- Count the boundary of each intermediate cover from the matched primary actions on
the literal compactifications and the specified relabeling of the decks. -/
theorem card_intermediateBoundary_eq_of_matched_literalModels
    {E κ : Type} [Field E] [Field κ] [IsAlgClosed κ] [Algebra E κ]
    {X₁ X₂ W₁ W₂ : Scheme} [IsIntegral X₁] [IsNormalIntegral X₁] [IsLocallyNoetherian X₁]
    [IsIntegral X₂] [IsNormalIntegral X₂] [IsLocallyNoetherian X₂]
    [Algebra κ X₁.functionField] [Algebra κ X₂.functionField]
    (Y₁ : FiniteEtale X₁) (hY₁ : IsGalois Y₁) (Y₂ : FiniteEtale X₂) (hY₂ : IsGalois Y₂)
    (w₁ : W₁ ⟶ Spec (.of E)) (w₂ : W₂ ⟶ Spec (.of E))
    (p₁ : Y₁.left ⟶ W₁) (p₂ : Y₂.left ⟶ W₂)
    (b₁ : Y₁.left ⟶ Spec (.of κ)) (b₂ : Y₂.left ⟶ Spec (.of κ))
    (S₁ : Set (Place κ X₁.functionField)) (S₂ : Set (Place κ X₂.functionField))
    {D₁ D₂ : Type*} [Group D₁] [Group D₂] [Finite D₁] (δ : D₁ ≃* D₂) :
    let : IsGalois Y₁ := hY₁
    let : IsGalois Y₂ := hY₂
    let : IsIntegral Y₁.left := isIntegral_left_of_isConnected_finiteEtale Y₁
    let : IsIntegral Y₂.left := isIntegral_left_of_isConnected_finiteEtale Y₂
    let F₁ := X₁.functionField
    let F₂ := X₂.functionField
    let L₁ := Y₁.left.functionField
    let L₂ := Y₂.left.functionField
    letI hL₁ : Field L₁ := inferInstanceAs (Field Y₁.left.functionField)
    letI hL₂ : Field L₂ := inferInstanceAs (Field Y₂.left.functionField)
    letI : AddCommGroup L₁ := hL₁.toAddCommGroup
    letI : AddCommGroup L₂ := hL₂.toAddCommGroup
    let : Algebra F₁ L₁ := finiteEtaleFunctionFieldAlgebra Y₁
    let : Algebra F₂ L₂ := finiteEtaleFunctionFieldAlgebra Y₂
    let : FiniteDimensional F₁ L₁ := finiteDimensional_functionField_of_finiteEtale_isConnected Y₁
    let : FiniteDimensional F₂ L₂ := finiteDimensional_functionField_of_finiteEtale_isConnected Y₂
    let : _root_.IsGalois F₁ L₁ := isGalois_functionField_of_isGalois_finiteEtale Y₁ hY₁
    let : _root_.IsGalois F₂ L₂ := isGalois_functionField_of_isGalois_finiteEtale Y₂ hY₂
    let : Algebra κ L₁ := ((algebraMap F₁ L₁).comp (algebraMap κ F₁)).toAlgebra
    let : Algebra κ L₂ := ((algebraMap F₂ L₂).comp (algebraMap κ F₂)).toAlgebra
    let : IsScalarTower κ F₁ L₁ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower κ F₂ L₂ := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (M₁ : FiniteStageBoundaryModel E κ F₁ w₁ p₁ b₁ S₁)
      (M₂ : FiniteStageBoundaryModel E κ F₂ w₂ p₂ b₂ S₂)
      (d₁ : D₁ ≃* Gal(L₁/F₁)) (d₂ : D₂ ≃* Gal(L₂/F₂))
      (hcyc₁ : ∀ s : Place.galoisPlacePreimage (L := L₁) S₁,
        IsCyclic (MulAction.stabilizer Gal(L₁/F₁) s))
      (hcyc₂ : ∀ s : Place.galoisPlacePreimage (L := L₂) S₂,
        IsCyclic (MulAction.stabilizer Gal(L₂/F₂) s))
      [CompactSpace Y₁.left] [CompactSpace Y₂.left]
      (Ω₁ Ω₂ : Type) [Field Ω₁] [Algebra L₁ Ω₁] [IsSepClosed Ω₁] [IsSepClosure L₁ Ω₁]
      [Field Ω₂] [Algebra L₂ Ω₂] [IsSepClosed Ω₂] [IsSepClosure L₂ Ω₂]
      (ℓ : ℕ) [Fact ℓ.Prime] (_hℓ : IsUnit (ℓ : κ))
      (z₁ : Spec (.of Ω₁) ⟶ Y₁.left) (z₂ : Spec (.of Ω₂) ⟶ Y₂.left)
      (_hz₁ : Y₁.left.genericExtensionMorphism Ω₁ = z₁)
      (_hz₂ : Y₂.left.genericExtensionMorphism Ω₂ = z₂),
      let C₁ := pointedGaloisCoverBoundaryPlaceChart Y₁ hY₁ S₁ d₁ M₁.finiteBoundary hcyc₁
      let C₂ := pointedGaloisCoverBoundaryPlaceChart Y₂ hY₂ S₂ d₂ M₂.finiteBoundary hcyc₂
      let inv₁ := fun d : D₁ =>
        ((finiteEtaleAutOpFunctionFieldMulEquiv Y₁ hY₁).symm (d₁ d)).unop.asIso.inv.left
      let inv₂ := fun d : D₂ =>
        ((finiteEtaleAutOpFunctionFieldMulEquiv Y₂ hY₂).symm (d₂ d)).unop.asIso.inv.left
      ∀ (e : AbelianProPQuotient ℓ (π₁ᵉᵗ(z₁)) ≃ₜ* AbelianProPQuotient ℓ (π₁ᵉᵗ(z₂)))
        (_hker : ((AbelianProPQuotient.map ℓ
            (fundamentalGroupHom M₁.geometricOpen z₁)).toMonoidHom.ker).map e.toMonoidHom =
          (AbelianProPQuotient.map ℓ (fundamentalGroupHom M₂.geometricOpen z₂)).toMonoidHom.ker)
        (_hdeck : PointedPrimaryDeckComparison ℓ z₁ z₂ δ inv₁ inv₂ e)
        (H : Subgroup D₁), Nat.card (C₁.IntermediateBoundary H) =
          Nat.card ((C₂.relabelDeck δ).IntermediateBoundary H) := by
  intro gal₁ gal₂ int₁ int₂ F₁ F₂ L₁ L₂
    alg₁ alg₂ dim₁ dim₂ g₁ g₂ base₁ base₂ tower₁ tower₂
    M₁ M₂ d₁ d₂ hcyc₁ hcyc₂ compact₁ compact₂ Ω₁ Ω₂ field₁ emb₁ sep₁ cl₁ field₂ emb₂ sep₂ cl₂
    ℓ prime hℓ z₁ z₂ hz₁ hz₂ C₁ C₂ inv₁ inv₂ e hker hdeck H
  let : IsCurveOver κ L₁ := M₁.isCurve
  let : IsCurveOver κ L₂ := M₂.isCurve
  let : Algebra.EssFiniteType κ L₁ := M₁.essentiallyFiniteType
  let : Algebra.EssFiniteType κ L₂ := M₂.essentiallyFiniteType
  let : IsOpenImmersion M₁.geometricOpen := M₁.geometricImmersion
  let : IsOpenImmersion M₂.geometricOpen := M₂.geometricImmersion
  let : Nonempty (M₁.geometricModel.openBoundaryPlaces M₁.geometricOpen) := M₁.nonemptyBoundary
  let : Nonempty (M₂.geometricModel.openBoundaryPlaces M₂.geometricOpen) := M₂.nonemptyBoundary
  exact card_intermediateBoundary_eq_of_matched_topCovers_at_points
    (K := κ) (K' := κ) Y₁ hY₁ Y₂ hY₂ S₁ S₂ d₁ (δ.trans d₂)
    M₁.finiteBoundary M₂.finiteBoundary hcyc₁ hcyc₂ M₁.geometricModel M₂.geometricModel
    M₁.geometricOpen M₁.dense M₂.geometricOpen M₂.dense
    M₁.functionFieldFormula M₂.functionFieldFormula M₁.boundaryFormula M₂.boundaryFormula
    Ω₁ Ω₂ ℓ hℓ hℓ z₁ z₂ hz₁ hz₂ e hker hdeck H

/-- Assemble the boundary comparison with the same choices of chart used by both
stabilizer calculations and the intermediate boundary count. -/
theorem exists_matchedBoundaryCharts_of_literalCounts
    {κ : Type} [Field κ] {X₁ X₂ : Scheme}
    [IsIntegral X₁] [IsNormalIntegral X₁] [IsLocallyNoetherian X₁]
    [IsIntegral X₂] [IsNormalIntegral X₂] [IsLocallyNoetherian X₂]
    [Algebra κ X₁.functionField] [Algebra κ X₂.functionField]
    (Y₁ : FiniteEtale X₁) (hY₁ : IsGalois Y₁) (Y₂ : FiniteEtale X₂) (hY₂ : IsGalois Y₂)
    (S₁ : Set (Place κ X₁.functionField)) (S₂ : Set (Place κ X₂.functionField))
    {D₁ D₂ G₁ G₂ : Type*} [Group D₁] [Group D₂] [Group G₁] [Group G₂]
    {P₁ P₂ : Type} (δ : D₁ ≃* D₂)
    (I₁ : P₁ → Subgroup G₁) (I₂ : P₂ → Subgroup G₂)
    (q₁ : G₁ →* D₁) (q₂ : G₂ →* D₂) :
    letI : IsGalois Y₁ := hY₁
    letI : IsGalois Y₂ := hY₂
    letI : IsIntegral Y₁.left := isIntegral_left_of_isConnected_finiteEtale Y₁
    letI : IsIntegral Y₂.left := isIntegral_left_of_isConnected_finiteEtale Y₂
    let F₁ := X₁.functionField
    let F₂ := X₂.functionField
    let L₁ := Y₁.left.functionField
    let L₂ := Y₂.left.functionField
    letI hL₁ : Field L₁ := inferInstanceAs (Field Y₁.left.functionField)
    letI hL₂ : Field L₂ := inferInstanceAs (Field Y₂.left.functionField)
    letI : AddCommGroup L₁ := hL₁.toAddCommGroup
    letI : AddCommGroup L₂ := hL₂.toAddCommGroup
    letI : Algebra F₁ L₁ := finiteEtaleFunctionFieldAlgebra Y₁
    letI : Algebra F₂ L₂ := finiteEtaleFunctionFieldAlgebra Y₂
    letI : FiniteDimensional F₁ L₁ := finiteDimensional_functionField_of_finiteEtale_isConnected Y₁
    letI : FiniteDimensional F₂ L₂ := finiteDimensional_functionField_of_finiteEtale_isConnected Y₂
    letI : _root_.IsGalois F₁ L₁ := isGalois_functionField_of_isGalois_finiteEtale Y₁ hY₁
    letI : _root_.IsGalois F₂ L₂ := isGalois_functionField_of_isGalois_finiteEtale Y₂ hY₂
    letI : Algebra κ L₁ := ((algebraMap F₁ L₁).comp (algebraMap κ F₁)).toAlgebra
    letI : Algebra κ L₂ := ((algebraMap F₂ L₂).comp (algebraMap κ F₂)).toAlgebra
    letI : IsScalarTower κ F₁ L₁ := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower κ F₂ L₂ := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (d₁ : D₁ ≃* Gal(L₁/F₁)) (d₂ : D₂ ≃* Gal(L₂/F₂))
      (hfin₁ : Finite (Place.galoisPlacePreimage (L := L₁) S₁))
      (hfin₂ : Finite (Place.galoisPlacePreimage (L := L₂) S₂))
      (hcyc₁ : ∀ s : Place.galoisPlacePreimage (L := L₁) S₁,
        IsCyclic (MulAction.stabilizer Gal(L₁/F₁) s))
      (hcyc₂ : ∀ s : Place.galoisPlacePreimage (L := L₂) S₂,
        IsCyclic (MulAction.stabilizer Gal(L₂/F₂) s)),
      let C₁ := pointedGaloisCoverBoundaryPlaceChart Y₁ hY₁ S₁ d₁ hfin₁ hcyc₁
      let C₂ := pointedGaloisCoverBoundaryPlaceChart Y₂ hY₂ S₂ d₂ hfin₂ hcyc₂
      Set.range (fun s => ((I₁ s).map q₁).map C₁.deck.toMonoidHom) =
        Set.range (MulAction.stabilizer Gal(C₁.L/C₁.F) : C₁.UpperBoundary → _) →
      Set.range (fun s => ((I₂ s).map q₂).map C₂.deck.toMonoidHom) =
        Set.range (MulAction.stabilizer Gal(C₂.L/C₂.F) : C₂.UpperBoundary → _) →
      (∀ H : Subgroup D₁, Nat.card (C₁.IntermediateBoundary H) =
        Nat.card ((C₂.relabelDeck δ).IntermediateBoundary H)) →
      ∃ L₁ : FiniteBoundaryPlaceChart D₁, ∃ L₂ : FiniteBoundaryPlaceChart D₂,
        Set.range (fun s => ((I₁ s).map q₁).map L₁.deck.toMonoidHom) =
          Set.range (MulAction.stabilizer Gal(L₁.L/L₁.F) : L₁.UpperBoundary → _) ∧
        Set.range (fun s => ((I₂ s).map q₂).map L₂.deck.toMonoidHom) =
          Set.range (MulAction.stabilizer Gal(L₂.L/L₂.F) : L₂.UpperBoundary → _) ∧
        ∀ H : Subgroup D₁, Nat.card (L₁.IntermediateBoundary H) =
          Nat.card ((L₂.relabelDeck δ).IntermediateBoundary H) := by
  intro F₁ F₂ L₁ L₂ d₁ d₂ hfin₁ hfin₂ hcyc₁ hcyc₂ C₁ C₂ h₁ h₂ hcount
  exact ⟨C₁, C₂, h₁, h₂, hcount⟩

/-- Count and compare the charts in the function-field context of their
literal models, using the stabilizer ranges in their original function fields. -/
theorem exists_matchedBoundaryCharts_of_literalModels
    {E κ : Type} [Field E] [Field κ] [IsAlgClosed κ] [Algebra E κ]
    {X₁ X₂ W₁ W₂ : Scheme} [IsIntegral X₁] [IsNormalIntegral X₁] [IsLocallyNoetherian X₁]
    [IsIntegral X₂] [IsNormalIntegral X₂] [IsLocallyNoetherian X₂]
    [Algebra κ X₁.functionField] [Algebra κ X₂.functionField]
    (Y₁ : FiniteEtale X₁) (hY₁ : IsGalois Y₁) (Y₂ : FiniteEtale X₂) (hY₂ : IsGalois Y₂)
    (w₁ : W₁ ⟶ Spec (.of E)) (w₂ : W₂ ⟶ Spec (.of E))
    (p₁ : Y₁.left ⟶ W₁) (p₂ : Y₂.left ⟶ W₂)
    (b₁ : Y₁.left ⟶ Spec (.of κ)) (b₂ : Y₂.left ⟶ Spec (.of κ))
    (S₁ : Set (Place κ X₁.functionField)) (S₂ : Set (Place κ X₂.functionField))
    {D₁ D₂ : Type*} [Group D₁] [Group D₂] [Finite D₁] (δ : D₁ ≃* D₂) :
    let : IsGalois Y₁ := hY₁
    let : IsGalois Y₂ := hY₂
    let : IsIntegral Y₁.left := isIntegral_left_of_isConnected_finiteEtale Y₁
    let : IsIntegral Y₂.left := isIntegral_left_of_isConnected_finiteEtale Y₂
    let F₁ := X₁.functionField
    let F₂ := X₂.functionField
    let L₁ := Y₁.left.functionField
    let L₂ := Y₂.left.functionField
    letI hL₁ : Field L₁ := inferInstanceAs (Field Y₁.left.functionField)
    letI hL₂ : Field L₂ := inferInstanceAs (Field Y₂.left.functionField)
    letI : AddCommGroup L₁ := hL₁.toAddCommGroup
    letI : AddCommGroup L₂ := hL₂.toAddCommGroup
    let : Algebra F₁ L₁ := finiteEtaleFunctionFieldAlgebra Y₁
    let : Algebra F₂ L₂ := finiteEtaleFunctionFieldAlgebra Y₂
    let : FiniteDimensional F₁ L₁ := finiteDimensional_functionField_of_finiteEtale_isConnected Y₁
    let : FiniteDimensional F₂ L₂ := finiteDimensional_functionField_of_finiteEtale_isConnected Y₂
    let : _root_.IsGalois F₁ L₁ := isGalois_functionField_of_isGalois_finiteEtale Y₁ hY₁
    let : _root_.IsGalois F₂ L₂ := isGalois_functionField_of_isGalois_finiteEtale Y₂ hY₂
    let : Algebra κ L₁ := ((algebraMap F₁ L₁).comp (algebraMap κ F₁)).toAlgebra
    let : Algebra κ L₂ := ((algebraMap F₂ L₂).comp (algebraMap κ F₂)).toAlgebra
    let : IsScalarTower κ F₁ L₁ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower κ F₂ L₂ := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (M₁ : FiniteStageBoundaryModel E κ F₁ w₁ p₁ b₁ S₁)
      (M₂ : FiniteStageBoundaryModel E κ F₂ w₂ p₂ b₂ S₂)
      (d₁ : D₁ ≃* Gal(L₁/F₁)) (d₂ : D₂ ≃* Gal(L₂/F₂))
      (_hcyc₁ : ∀ s : Place.galoisPlacePreimage (L := L₁) S₁,
        IsCyclic (MulAction.stabilizer Gal(L₁/F₁) s))
      (_hcyc₂ : ∀ s : Place.galoisPlacePreimage (L := L₂) S₂,
        IsCyclic (MulAction.stabilizer Gal(L₂/F₂) s))
      [CompactSpace Y₁.left] [CompactSpace Y₂.left]
      (Ω₁ Ω₂ : Type) [Field Ω₁] [Algebra L₁ Ω₁] [IsSepClosed Ω₁] [IsSepClosure L₁ Ω₁]
      [Field Ω₂] [Algebra L₂ Ω₂] [IsSepClosed Ω₂] [IsSepClosure L₂ Ω₂]
      (ℓ : ℕ) [Fact ℓ.Prime] (_hℓ : IsUnit (ℓ : κ))
      (z₁ : Spec (.of Ω₁) ⟶ Y₁.left) (z₂ : Spec (.of Ω₂) ⟶ Y₂.left)
      (_hz₁ : Y₁.left.genericExtensionMorphism Ω₁ = z₁)
      (_hz₂ : Y₂.left.genericExtensionMorphism Ω₂ = z₂),
      let inv₁ := fun d : D₁ =>
        ((finiteEtaleAutOpFunctionFieldMulEquiv Y₁ hY₁).symm (d₁ d)).unop.asIso.inv.left
      let inv₂ := fun d : D₂ =>
        ((finiteEtaleAutOpFunctionFieldMulEquiv Y₂ hY₂).symm (d₂ d)).unop.asIso.inv.left
      ∀ (e : AbelianProPQuotient ℓ (π₁ᵉᵗ(z₁)) ≃ₜ* AbelianProPQuotient ℓ (π₁ᵉᵗ(z₂)))
        (_hker : ((AbelianProPQuotient.map ℓ
            (fundamentalGroupHom M₁.geometricOpen z₁)).toMonoidHom.ker).map e.toMonoidHom =
          (AbelianProPQuotient.map ℓ (fundamentalGroupHom M₂.geometricOpen z₂)).toMonoidHom.ker)
        (_hdeck : PointedPrimaryDeckComparison ℓ z₁ z₂ δ inv₁ inv₂ e)
        {G₁ G₂ : Type*} [Group G₁] [Group G₂] {B₁ B₂ : Type}
        (I₁ : B₁ → Subgroup G₁) (I₂ : B₂ → Subgroup G₂)
        (q₁ : G₁ →* D₁) (q₂ : G₂ →* D₂)
        (_range₁ : Set.range (fun s => ((I₁ s).map q₁).map d₁.toMonoidHom) =
          Set.range (MulAction.stabilizer Gal(L₁/F₁) :
            Place.galoisPlacePreimage (L := L₁) S₁ → _))
        (_range₂ : Set.range (fun s => ((I₂ s).map q₂).map d₂.toMonoidHom) =
          Set.range (MulAction.stabilizer Gal(L₂/F₂) :
            Place.galoisPlacePreimage (L := L₂) S₂ → _)),
        ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet.FiniteBoundaryChartPairMatches
          I₁ I₂ q₁ q₂ δ := by
  intro gal₁ gal₂ int₁ int₂ F₁ F₂ L₁ L₂
    alg₁ alg₂ dim₁ dim₂ g₁ g₂ base₁ base₂ tower₁ tower₂
    M₁ M₂ d₁ d₂ hcyc₁ hcyc₂ compact₁ compact₂ Ω₁ Ω₂ field₁ emb₁ sep₁ cl₁ field₂ emb₂ sep₂ cl₂
    ℓ prime hℓ z₁ z₂ hz₁ hz₂ inv₁ inv₂ e hker hdeck G₁ G₂ group₁ group₂ B₁ B₂
    I₁ I₂ q₁ q₂ range₁ range₂
  have cardinalities := card_intermediateBoundary_eq_of_matched_literalModels
    (κ := κ) Y₁ hY₁ Y₂ hY₂ w₁ w₂ p₁ p₂ b₁ b₂ S₁ S₂ δ M₁ M₂ d₁ d₂ hcyc₁ hcyc₂
    Ω₁ Ω₂ ℓ hℓ z₁ z₂ hz₁ hz₂ e hker hdeck
  let C₁ := pointedGaloisCoverBoundaryPlaceChart Y₁ hY₁ S₁ d₁ M₁.finiteBoundary hcyc₁
  let C₂ := pointedGaloisCoverBoundaryPlaceChart Y₂ hY₂ S₂ d₂ M₂.finiteBoundary hcyc₂
  have chartRange₁ := pointedBoundaryChart_stabilizer_range
    Y₁ hY₁ S₁ I₁ q₁ d₁ M₁.finiteBoundary hcyc₁ range₁
  have chartRange₂ := pointedBoundaryChart_stabilizer_range
    Y₂ hY₂ S₂ I₂ q₂ d₂ M₂.finiteBoundary hcyc₂ range₂
  exact ⟨C₁, C₂, chartRange₁, chartRange₂, cardinalities⟩

section BoundaryModelPrimaryKernel

variable (k E κ : Type) [baseField : Field k]
  [basePerfect : PerfectField k]
  [baseFG : Field.FG k]
  [Field E]
  [baseAlgebra : Algebra k E]
  [baseFinite : Module.Finite k E]
  [Field κ]
  [Algebra E κ]
  [IsAlgClosure E κ]
  [IsSepClosure E κ]
  {W₁ W₂ : Scheme} [IsIntegral W₁]
  [IsIntegral W₂]
  [CompactSpace W₁]
  [CompactSpace W₂]
  [QuasiSeparatedSpace W₁]
  [QuasiSeparatedSpace W₂]
  (w₁ : W₁ ⟶ Spec (.of E)) (w₂ : W₂ ⟶ Spec (.of E))

local notation "bE" => Spec.algebraMap E κ
local notation "Y₁" => (pullback (Spec.algebraMap E κ) w₁ : Scheme)
local notation "Y₂" => (pullback (Spec.algebraMap E κ) w₂ : Scheme)

variable [IsIntegral (pullback (Spec.algebraMap E κ) w₁ : Scheme)]
  [IsIntegral (pullback (Spec.algebraMap E κ) w₂ : Scheme)]
  {F₁ F₂ : Type} [Field F₁]
  [Field F₂]
  [Algebra κ F₁]
  [Algebra κ F₂]
  [Algebra κ (pullback (Spec.algebraMap E κ) w₁ : Scheme).functionField]
  [Algebra κ (pullback (Spec.algebraMap E κ) w₂ : Scheme).functionField]
  [Algebra F₁ (pullback (Spec.algebraMap E κ) w₁ : Scheme).functionField]
  [Algebra F₂ (pullback (Spec.algebraMap E κ) w₂ : Scheme).functionField]
  [IsScalarTower κ F₁ (pullback (Spec.algebraMap E κ) w₁ : Scheme).functionField]
  [IsScalarTower κ F₂ (pullback (Spec.algebraMap E κ) w₂ : Scheme).functionField]
  [FiniteDimensional F₁ (pullback (Spec.algebraMap E κ) w₁ : Scheme).functionField]
  [FiniteDimensional F₂ (pullback (Spec.algebraMap E κ) w₂ : Scheme).functionField]
  [_root_.IsGalois F₁ (pullback (Spec.algebraMap E κ) w₁ : Scheme).functionField]
  [_root_.IsGalois F₂ (pullback (Spec.algebraMap E κ) w₂ : Scheme).functionField]
  {S₁ : Set (Place κ F₁)} {S₂ : Set (Place κ F₂)}
  (M₁ : FiniteStageBoundaryModel E κ F₁ (W := W₁)
    (Y := (pullback (Spec.algebraMap E κ) w₁ : Scheme))
    w₁ (pullback.snd (Spec.algebraMap E κ) w₁) (pullback.fst (Spec.algebraMap E κ) w₁) S₁)
  (M₂ : FiniteStageBoundaryModel E κ F₂ (W := W₂)
    (Y := (pullback (Spec.algebraMap E κ) w₂ : Scheme))
    w₂ (pullback.snd (Spec.algebraMap E κ) w₂) (pullback.fst (Spec.algebraMap E κ) w₂) S₂)
  {Ω₁ Ω₂ : Type} [Field Ω₁]
  [Field Ω₂]
  [IsSepClosed Ω₁]
  [IsSepClosed Ω₂]
  [Algebra κ Ω₁]
  [Algebra κ Ω₂]
  [Algebra E Ω₁]
  [Algebra E Ω₂]
  [IsScalarTower E κ Ω₁]
  [IsScalarTower E κ Ω₂]

include baseField basePerfect baseFG baseAlgebra baseFinite in
/-- Compare the primary kernels using the recorded embeddings of each
literal model. Every field instance is fixed by the supplied models or points. -/
theorem boundaryModels_primaryKernel
    (z₁ : Spec (.of Ω₁) ⟶ (Y₁)) (z₂ : Spec (.of Ω₂) ⟶ (Y₂))
    (y₁ : Spec (.of Ω₁) ⟶ W₁) (y₂ : Spec (.of Ω₂) ⟶ W₂)
    (hz₁ : z₁ ≫ pullback.snd bE w₁ = y₁) (hz₂ : z₂ ≫ pullback.snd bE w₂ = y₂)
    (fields₁ : FiniteStageGenericFields E κ Ω₁ (W := W₁) (Y := Y₁)
      w₁ y₁ z₁ (pullback.fst bE w₁))
    (fields₂ : FiniteStageGenericFields E κ Ω₂ (W := W₂) (Y := Y₂)
      w₂ y₂ z₂ (pullback.fst bE w₂))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : E))
    (A : AbelianProPQuotient ℓ (π₁ᵉᵗ(z₁)) ≃ₜ* AbelianProPQuotient ℓ (π₁ᵉᵗ(z₂)))
    (hA : ∀ s a,
      A (geometricPrimaryGaloisAut E κ (X := W₁) w₁ z₁ ℓ s a) =
        geometricPrimaryGaloisAut E κ (X := W₂) w₂ z₂ ℓ s (A a)) :
    ((AbelianProPQuotient.map ℓ
      (fundamentalGroupHom M₁.geometricOpen z₁)).toMonoidHom.ker).map
      A.toMonoidHom =
      (AbelianProPQuotient.map ℓ (fundamentalGroupHom M₂.geometricOpen z₂)).toMonoidHom.ker := by
  let : Algebra W₁.functionField Ω₁ := fields₁.arithmeticEmbedding.toAlgebra
  let : Algebra W₂.functionField Ω₂ := fields₂.arithmeticEmbedding.toAlgebra
  let : Algebra (Y₁).functionField Ω₁ := fields₁.geometricEmbedding.toAlgebra
  let : Algebra (Y₂).functionField Ω₂ := fields₂.geometricEmbedding.toAlgebra
  let : IsSepClosure W₁.functionField Ω₁ := fields₁.arithmeticClosure
  let : IsSepClosure W₂.functionField Ω₂ := fields₂.arithmeticClosure
  let : IsSepClosure (Y₁).functionField Ω₁ := fields₁.geometricClosure
  let : IsSepClosure (Y₂).functionField Ω₂ := fields₂.geometricClosure
  let : Algebra E W₁.functionField := (baseToFunctionField (C := W₁) w₁).toAlgebra
  let : Algebra E W₂.functionField := (baseToFunctionField (C := W₂) w₂).toAlgebra
  let : IsScalarTower E W₁.functionField Ω₁ := fields₁.arithmeticTower
  let : IsScalarTower E W₂.functionField Ω₂ := fields₂.arithmeticTower
  let : IsProper M₁.arithmeticBase := M₁.proper
  let : IsProper M₂.arithmeticBase := M₂.proper
  let : SmoothOfRelativeDimension 1 M₁.arithmeticBase := M₁.smooth
  let : SmoothOfRelativeDimension 1 M₂.arithmeticBase := M₂.smooth
  let : GeometricallyIntegral M₁.arithmeticBase := M₁.geometricallyIntegral
  let : GeometricallyIntegral M₂.arithmeticBase := M₂.geometricallyIntegral
  let : IsIntegral M₁.arithmeticCurve :=
    GeometricallyIntegral.isIntegral_of_subsingleton M₁.arithmeticBase
  let : IsIntegral M₂.arithmeticCurve :=
    GeometricallyIntegral.isIntegral_of_subsingleton M₂.arithmeticBase
  let : IsOpenImmersion M₁.arithmeticOpen := M₁.arithmeticImmersion
  let : IsOpenImmersion M₂.arithmeticOpen := M₂.arithmeticImmersion
  exact equivariantPrimary_compactificationKernel_of_literalTopBoundaryModels
    k E κ (U₁ := W₁) (U₂ := W₂)
    M₁.arithmeticBase M₂.arithmeticBase M₁.arithmeticOpen M₂.arithmeticOpen w₁ w₂
    (Ω₁ := Ω₁) (Ω₂ := Ω₂) M₁.arithmeticOverBase M₂.arithmeticOverBase
    (L₁ := (Y₁).functionField) (L₂ := (Y₂).functionField)
    M₁.geometricModel M₂.geometricModel M₁.geometricIso M₂.geometricIso
    M₁.geometricOpen M₂.geometricOpen M₁.modelOverBase M₂.modelOverBase
    M₁.geometricProjection M₂.geometricProjection M₁.geometricOverBase M₂.geometricOverBase
    z₁ z₂ fields₁.geometricPoint fields₂.geometricPoint
    (hz₁.trans fields₁.arithmeticPoint.symm) (hz₂.trans fields₂.arithmeticPoint.symm)
    fields₁.overCoefficients fields₂.overCoefficients ℓ hℓ A hA

end BoundaryModelPrimaryKernel

section LiteralPullbackChartAssembly

variable (k E κ : Type) [baseField : Field k] [basePerfect : PerfectField k] [baseFG : Field.FG k]
  [Field E] [baseAlgebra : Algebra k E] [baseFinite : Module.Finite k E]
  [Field κ] [Algebra E κ] [IsAlgClosed κ] [IsAlgClosure E κ] [IsSepClosure E κ]
  {W₁ W₂ X₁ X₂ : Scheme} [IsIntegral W₁] [IsIntegral W₂]
  [CompactSpace W₁] [CompactSpace W₂] [QuasiSeparatedSpace W₁] [QuasiSeparatedSpace W₂]
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsLocallyNoetherian X₁]
  [IsIntegral X₂] [IsNormalIntegral X₂] [IsLocallyNoetherian X₂]
  [Algebra κ X₁.functionField] [Algebra κ X₂.functionField]
  (w₁ : W₁ ⟶ Spec (.of E)) (w₂ : W₂ ⟶ Spec (.of E))
  (p₁ : (pullback (Spec.algebraMap E κ) w₁ : Scheme) ⟶ X₁)
  (p₂ : (pullback (Spec.algebraMap E κ) w₂ : Scheme) ⟶ X₂)
  [etale₁ : IsFiniteEtale p₁] [etale₂ : IsFiniteEtale p₂]

local notation "bE" => Spec.algebraMap E κ
local notation "Z₁" => (pullback (Spec.algebraMap E κ) w₁ : Scheme)
local notation "Z₂" => (pullback (Spec.algebraMap E κ) w₂ : Scheme)
local notation "Y₁" => FiniteEtale.mk p₁
local notation "Y₂" => FiniteEtale.mk p₂

include baseField basePerfect baseFG baseAlgebra baseFinite in
/-- Count matched charts of the literal finite étale pullbacks using the
same models and field embeddings for the compactification kernels. -/
theorem exists_matchedBoundaryCharts_of_literalPullbacks
    (g₁ : IsGalois Y₁) (g₂ : IsGalois Y₂)
    (S₁ : Set (Place κ X₁.functionField)) (S₂ : Set (Place κ X₂.functionField))
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    [Algebra κ Ω₁] [Algebra κ Ω₂] [Algebra E Ω₁] [Algebra E Ω₂]
    [IsScalarTower E κ Ω₁] [IsScalarTower E κ Ω₂]
    [compactZ₁ : CompactSpace (Z₁)] [compactZ₂ : CompactSpace (Z₂)]
    {D₁ D₂ : Type*} [Group D₁] [Group D₂] [Finite D₁] (δ : D₁ ≃* D₂)
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] {B₁ B₂ : Type}
    (I₁ : B₁ → Subgroup G₁) (I₂ : B₂ → Subgroup G₂)
    (q₁ : G₁ →* D₁) (q₂ : G₂ →* D₂) :
    let : IsGalois Y₁ := g₁
    let : IsGalois Y₂ := g₂
    let integral₁ : IsIntegral (Y₁).left := isIntegral_left_of_isConnected_finiteEtale Y₁
    let integral₂ : IsIntegral (Y₂).left := isIntegral_left_of_isConnected_finiteEtale Y₂
    let : IsIntegral (Z₁) := integral₁
    let : IsIntegral (Z₂) := integral₂
    let F₁ := X₁.functionField
    let F₂ := X₂.functionField
    let L₁ := (Y₁).left.functionField
    let L₂ := (Y₂).left.functionField
    let ext₁ : Algebra F₁ L₁ := finiteEtaleFunctionFieldAlgebra Y₁
    let ext₂ : Algebra F₂ L₂ := finiteEtaleFunctionFieldAlgebra Y₂
    let base₁ : Algebra κ L₁ := ((algebraMap F₁ L₁).comp (algebraMap κ F₁)).toAlgebra
    let base₂ : Algebra κ L₂ := ((algebraMap F₂ L₂).comp (algebraMap κ F₂)).toAlgebra
    let tower₁ : IsScalarTower κ F₁ L₁ := IsScalarTower.of_algebraMap_eq' rfl
    let tower₂ : IsScalarTower κ F₂ L₂ := IsScalarTower.of_algebraMap_eq' rfl
    let finite₁ : FiniteDimensional F₁ L₁ :=
      finiteDimensional_functionField_of_finiteEtale_isConnected Y₁
    let finite₂ : FiniteDimensional F₂ L₂ :=
      finiteDimensional_functionField_of_finiteEtale_isConnected Y₂
    let gal₁ : _root_.IsGalois F₁ L₁ := isGalois_functionField_of_isGalois_finiteEtale Y₁ g₁
    let gal₂ : _root_.IsGalois F₂ L₂ := isGalois_functionField_of_isGalois_finiteEtale Y₂ g₂
    let : Algebra F₁ (Z₁).functionField := ext₁
    let : Algebra F₂ (Z₂).functionField := ext₂
    let : Algebra κ (Z₁).functionField := base₁
    let : Algebra κ (Z₂).functionField := base₂
    let : IsScalarTower κ F₁ (Z₁).functionField := tower₁
    let : IsScalarTower κ F₂ (Z₂).functionField := tower₂
    let : FiniteDimensional F₁ (Z₁).functionField := finite₁
    let : FiniteDimensional F₂ (Z₂).functionField := finite₂
    let : _root_.IsGalois F₁ (Z₁).functionField := gal₁
    let : _root_.IsGalois F₂ (Z₂).functionField := gal₂
    FiniteStageBoundaryModel E κ F₁ (W := W₁) (Y := Z₁)
        w₁ (pullback.snd bE w₁) (pullback.fst bE w₁) S₁ →
    FiniteStageBoundaryModel E κ F₂ (W := W₂) (Y := Z₂)
        w₂ (pullback.snd bE w₂) (pullback.fst bE w₂) S₂ →
    ∀ (d₁ : D₁ ≃* Gal(L₁/F₁)) (d₂ : D₂ ≃* Gal(L₂/F₂))
      (_hcyc₁ : ∀ s : Place.galoisPlacePreimage (L := L₁) S₁,
        IsCyclic (MulAction.stabilizer Gal(L₁/F₁) s))
      (_hcyc₂ : ∀ s : Place.galoisPlacePreimage (L := L₂) S₂,
        IsCyclic (MulAction.stabilizer Gal(L₂/F₂) s))
      (z₁ : Spec (.of Ω₁) ⟶ (Z₁)) (z₂ : Spec (.of Ω₂) ⟶ (Z₂))
      (y₁ : Spec (.of Ω₁) ⟶ W₁) (y₂ : Spec (.of Ω₂) ⟶ W₂)
      (_hz₁ : z₁ ≫ pullback.snd bE w₁ = y₁) (_hz₂ : z₂ ≫ pullback.snd bE w₂ = y₂)
      (_fields₁ : FiniteStageGenericFields E κ Ω₁ (W := W₁) (Y := Z₁)
        w₁ y₁ z₁ (pullback.fst bE w₁))
      (_fields₂ : FiniteStageGenericFields E κ Ω₂ (W := W₂) (Y := Z₂)
        w₂ y₂ z₂ (pullback.fst bE w₂))
      (ℓ : ℕ) [Fact ℓ.Prime] (_hℓ : IsUnit (ℓ : E)) (_hℓκ : IsUnit (ℓ : κ))
      (A : AbelianProPQuotient ℓ (π₁ᵉᵗ(z₁)) ≃ₜ* AbelianProPQuotient ℓ (π₁ᵉᵗ(z₂)))
      (_hA : ∀ s a, A (geometricPrimaryGaloisAut E κ (X := W₁) w₁ z₁ ℓ s a) =
        geometricPrimaryGaloisAut E κ (X := W₂) w₂ z₂ ℓ s (A a)),
      let inv₁ := fun d : D₁ =>
        ((finiteEtaleAutOpFunctionFieldMulEquiv Y₁ g₁).symm (d₁ d)).unop.asIso.inv.left
      let inv₂ := fun d : D₂ =>
        ((finiteEtaleAutOpFunctionFieldMulEquiv Y₂ g₂).symm (d₂ d)).unop.asIso.inv.left
      PointedPrimaryDeckComparison ℓ z₁ z₂ δ inv₁ inv₂ A →
      Set.range (fun s => ((I₁ s).map q₁).map d₁.toMonoidHom) =
        Set.range (MulAction.stabilizer Gal(L₁/F₁) : Place.galoisPlacePreimage (L := L₁) S₁ → _) →
      Set.range (fun s => ((I₂ s).map q₂).map d₂.toMonoidHom) =
        Set.range (MulAction.stabilizer Gal(L₂/F₂) : Place.galoisPlacePreimage (L := L₂) S₂ → _) →
      ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet.FiniteBoundaryChartPairMatches
        I₁ I₂ q₁ q₂ δ := by
  intro coverGalois₁ coverGalois₂ integral₁ integral₂ literalIntegral₁ literalIntegral₂ F₁ F₂ L₁ L₂
    ext₁ ext₂ base₁ base₂ tower₁ tower₂ finite₁ finite₂ gal₁ gal₂
    literalExt₁ literalExt₂ literalBase₁ literalBase₂ literalTower₁ literalTower₂
    literalFinite₁ literalFinite₂ literalGal₁ literalGal₂
    M₁ M₂ d₁ d₂ hcyc₁ hcyc₂ z₁ z₂ y₁ y₂ hz₁ hz₂ fields₁ fields₂ ℓ prime hℓ hℓκ A hA
    inv₁ inv₂ hdeck hrange₁ hrange₂
  let : CompactSpace (Y₁).left := compactZ₁
  let : CompactSpace (Y₂).left := compactZ₂
  let geom₁ : Algebra (Y₁).left.functionField Ω₁ := fields₁.geometricEmbedding.toAlgebra
  let geom₂ : Algebra (Y₂).left.functionField Ω₂ := fields₂.geometricEmbedding.toAlgebra
  let sep₁ : IsSepClosure (Y₁).left.functionField Ω₁ := fields₁.geometricClosure
  let sep₂ : IsSepClosure (Y₂).left.functionField Ω₂ := fields₂.geometricClosure
  have hker := boundaryModels_primaryKernel k E κ w₁ w₂ M₁ M₂
    z₁ z₂ y₁ y₂ hz₁ hz₂ fields₁ fields₂ ℓ hℓ A hA
  exact exists_matchedBoundaryCharts_of_literalModels
    (κ := κ) Y₁ g₁ Y₂ g₂ w₁ w₂ (pullback.snd bE w₁) (pullback.snd bE w₂)
    (pullback.fst bE w₁) (pullback.fst bE w₂) S₁ S₂ δ M₁ M₂ d₁ d₂ hcyc₁ hcyc₂
    Ω₁ Ω₂ ℓ hℓκ z₁ z₂ fields₁.geometricPoint fields₂.geometricPoint A hker hdeck
    I₁ I₂ q₁ q₂ hrange₁ hrange₂

end LiteralPullbackChartAssembly

end EtaleFundamentalGroups.Tame
