module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedBoundaryCover
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteStageTopPrimaryCoordinateChoice
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MatchedLiteralBoundaryCounts
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MatchedOpenBoundaryChartsAt
public import Nyll.AnabelianGeometry.WeightFiltration.MatchedPointedDeckActions
public import Nyll.AnabelianGeometry.WeightFiltration.MatchedTopPrimaryComparisonChoice
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaCofinalAssembly
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMarkedOneBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.TameTopDeckPointing

/-! # Matched finite charts of the original marked arithmetic quotients -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open EtaleFundamentalGroups.Inertia SchemeTheory ProCGroups ProCGroups.ProC
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame


attribute [local instance] FiniteBoundaryPlaceChart.baseField FiniteBoundaryPlaceChart.lowerField
  FiniteBoundaryPlaceChart.upperField FiniteBoundaryPlaceChart.baseLower
  FiniteBoundaryPlaceChart.baseUpper FiniteBoundaryPlaceChart.fieldExtension
  FiniteBoundaryPlaceChart.scalarTower FiniteBoundaryPlaceChart.finiteExtension
  FiniteBoundaryPlaceChart.galoisExtension

variable (k κ : Type) [Field k] [Field κ] [PerfectField k] [Field.FG k]
  [Algebra k κ] [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ]
  {C₁ C₂ X₁ X₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral X₁] [IsIntegral X₂]
  [IsNormalIntegral X₁] [IsNormalIntegral X₂] [IsLocallyNoetherian X₁] [IsLocallyNoetherian X₂]
  [CompactSpace X₁] [CompactSpace X₂] [QuasiSeparatedSpace X₁] [QuasiSeparatedSpace X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
  [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
  (j₁ : X₁ ⟶ C₁) (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  [QuasiCompact (j₁ ≫ c₁)] [QuasiCompact (j₂ ≫ c₂)]
  [QuasiSeparated (j₁ ≫ c₁)] [QuasiSeparated (j₂ ≫ c₂)]
  [IsNormalIntegral (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)]
  [IsNormalIntegral (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)]
  [IsLocallyNoetherian (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)]
  [IsLocallyNoetherian (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)]
  {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  [Algebra X₁.functionField Ω₁] [Algebra X₂.functionField Ω₂]
  [IsSepClosure X₁.functionField Ω₁] [IsSepClosure X₂.functionField Ω₂]
  [Algebra κ Ω₁] [Algebra κ Ω₂] [Algebra k Ω₁] [Algebra k Ω₂]
  [IsScalarTower k κ Ω₁] [IsScalarTower k κ Ω₂]
  [Algebra (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁)).functionField Ω₁]
  [Algebra (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂)).functionField Ω₂]
  [IsSepClosure (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁)).functionField Ω₁]
  [IsSepClosure (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂)).functionField Ω₂]
  [∀ s : OriginalGeometricBoundaryPlace k κ c₁ j₁, Algebra s.val.toValuationSubring Ω₁]
  [∀ s : OriginalGeometricBoundaryPlace k κ c₂ j₂, Algebra s.val.toValuationSubring Ω₂]
  [∀ s : OriginalGeometricBoundaryPlace k κ c₁ j₁, IsScalarTower s.val.toValuationSubring
    (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁)).functionField Ω₁]
  [∀ s : OriginalGeometricBoundaryPlace k κ c₂ j₂, IsScalarTower s.val.toValuationSubring
    (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂)).functionField Ω₂]
  (Q₁ : ∀ s : OriginalGeometricBoundaryPlace k κ c₁ j₁,
    Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω₁))
  (Q₂ : ∀ s : OriginalGeometricBoundaryPlace k κ c₂ j₂,
    Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω₂))
  [∀ s, (Q₁ s).IsMaximal] [∀ s, (Q₂ s).IsMaximal]

local notation "b" => Spec.algebraMap k κ
local notation "f₁" => j₁ ≫ c₁
local notation "f₂" => j₂ ≫ c₂
local notation "Xg₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)
local notation "Xg₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)
local notation "y₁" => Scheme.genericExtensionMorphism Xg₁ Ω₁
local notation "y₂" => Scheme.genericExtensionMorphism Xg₂ Ω₂
local notation "x₁" => y₁ ≫ Limits.pullback.snd b f₁
local notation "x₂" => y₂ ≫ Limits.pullback.snd b f₂
local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁
local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

variable (sigma sigma' : Set ℕ)

local notation "a₁" => TwoPrimeSet.arithmeticAbelianProjection sigma sigma' π₁
local notation "a₂" => TwoPrimeSet.arithmeticAbelianProjection sigma sigma' π₂
local notation "A₁" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom a₁)
local notation "A₂" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom a₂)
local notation "I₁" => intrinsicGeometricBoundaryInertia k κ c₁ j₁ Ω₁ Q₁ sigma sigma'
local notation "I₂" => intrinsicGeometricBoundaryInertia k κ c₂ j₂ Ω₂ Q₂ sigma sigma'

-- Each geometric field chart retains its dependent deck and primary group coordinates.
omit [QuasiSeparated (j₁ ≫ c₁)] [QuasiSeparated (j₂ ≫ c₂)] in
/-- The actual covers over matched open arithmetic sections compare the
original cusp inertia images and the actual intermediate boundary counts. -/
theorem tameMarked_openBoundaryCharts_at
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) (hs : sigma ⊆ sigma') (hm : ℓ ∈ sigma)
    (h₁ : Nonempty (OriginalGeometricBoundaryPlace k κ c₁ j₁))
    (h₂ : Nonempty (OriginalGeometricBoundaryPlace k κ c₂ j₂))
    (hx₁ : x₁ = X₁.genericExtensionMorphism Ω₁) (hx₂ : x₂ = X₂.genericExtensionMorphism Ω₂)
    (hκ₁ : y₁ ≫ Limits.pullback.fst b f₁ = ξ κ Ω₁)
    (hκ₂ : y₂ ≫ Limits.pullback.fst b f₂ = ξ κ Ω₂)
    (hb₁ : x₁ ≫ f₁ = ξ k Ω₁) (hb₂ : x₂ ≫ f₂ = ξ k Ω₂)
    (hc₁ : fieldFiberExtensionIso k κ Ω₁ ≪≫ (eqToIso (congrArg fiber hb₁)).symm =
      ((nonempty_fiber_iso (x₁ ≫ f₁) (ξ k κ)).some).symm)
    (hc₂ : fieldFiberExtensionIso k κ Ω₂ ≪≫ (eqToIso (congrArg fiber hb₂)).symm =
      ((nonempty_fiber_iso (x₂ ≫ f₂) (ξ k κ)).some).symm)
    (e : TwoPrimeSet.ArithmeticQuotient sigma sigma' (π₁).toMonoidHom.ker ≃ₜ*
      TwoPrimeSet.ArithmeticQuotient sigma sigma' (π₂).toMonoidHom.ker)
    (he : ∀ g, TwoPrimeSet.arithmeticProjection sigma sigma' π₂ (e g) =
      TwoPrimeSet.arithmeticProjection sigma sigma' π₁ g)
    (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' π₁))
    (E : IntermediateField k κ) [Module.Finite k E] [IsFiniteEtale (Spec.algebraMap k E)]
    [IsSepClosure E κ] [IsAlgClosure E κ] [PerfectField E]
    (B₁ : PointedFiniteStageCover k κ E f₁ x₁
      (TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' π₁ U
        (tameProjection c₁ j₁ x₁)).toOpenSubgroup)
    (B₂ : PointedFiniteStageCover k κ E f₂ x₂
      (TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' π₂
        (TwoPrimeSet.abelianFirstCoverSectionOfMarked sigma sigma' π₁ π₂ e he U)
        (tameProjection c₂ j₂ x₂)).toOpenSubgroup) :
    TwoPrimeSet.MatchedOpenBoundaryChartsAt sigma sigma' π₁ π₂ e he
      (fun s => (I₁ s : Subgroup A₁)) (fun s => (I₂ s : Subgroup A₂)) U := by
  have hℓκ : IsUnit (ℓ : κ) :=
    (map_natCast (algebraMap k κ) ℓ) ▸ hℓ.map (algebraMap k κ)
  have hℓE : IsUnit (ℓ : E) :=
    (map_natCast (algebraMap k E) ℓ) ▸ hℓ.map (algebraMap k E)
  as_aux_lemma =>
    change
      let V := TwoPrimeSet.abelianFirstCoverSectionOfMarked sigma sigma' π₁ π₂ e he U
      let δ := TwoPrimeSet.abelianFirstOpenDeckEquivOfMarked sigma sigma' π₁ π₂ e he U
      let q₁ := QuotientGroup.mk' (geometricCoverOpenNormal a₁ U : Subgroup A₁)
      let q₂ := QuotientGroup.mk' (geometricCoverOpenNormal a₂ V : Subgroup A₂)
      TwoPrimeSet.FiniteBoundaryChartPairMatches
        (fun s => (I₁ s : Subgroup A₁)) (fun s => (I₂ s : Subgroup A₂)) q₁ q₂ δ.toMulEquiv
    intro V δ q₁ q₂
    let W₁ := B₁.cover
    let W₂ := B₂.cover
    let w₁ : W₁.left ⟶ Spec (.of E) := W₁.hom ≫ Limits.pullback.fst (Spec.algebraMap k E) f₁
    let w₂ : W₂.left ⟶ Spec (.of E) := W₂.hom ≫ Limits.pullback.fst (Spec.algebraMap k E) f₂
    let p₁ := finiteStageGeometricCoverMap k κ E f₁ W₁
    let p₂ := finiteStageGeometricCoverMap k κ E f₂ W₂
    let Y₁ : FiniteEtale Xg₁ := FiniteEtale.mk p₁
    let Y₂ : FiniteEtale Xg₂ := FiniteEtale.mk p₂
    let S₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap b c₁ j₁)
    let S₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap b c₂ j₂)
    have hS₁ : S₁.Nonempty := (Set.nonempty_coe_sort (s := S₁)).mp h₁
    have hS₂ : S₂.Nonempty := (Set.nonempty_coe_sort (s := S₂)).mp h₂
    let : ConnectedSpace W₁.left := B₁.connected
    let : ConnectedSpace W₂.left := B₂.connected
    let : IsConnected W₁ := isConnected_of_connectedSpace_left W₁
    let : IsConnected W₂ := isConnected_of_connectedSpace_left W₂
    let : ConnectedSpace (Limits.pullback (Spec.algebraMap E κ) w₁ : Scheme) :=
      B₁.geometricConnected
    let : ConnectedSpace (Limits.pullback (Spec.algebraMap E κ) w₂ : Scheme) :=
      B₂.geometricConnected
    have data₁ := markedBoundaryCover k κ E c₁ j₁ x₁ sigma sigma' U B₁ y₁ rfl hS₁ hx₁ hκ₁ hb₁ hc₁
    let marking₁ := data₁.marking
    let z₁ := marking₁.point
    let hz₁ := marking₁.overArithmetic
    let hp₁ := marking₁.overGeometric
    let hY₁ := marking₁.galois
    let d₁ := marking₁.deck
    let hd₁ := marking₁.deckFormula
    have data₂ := markedBoundaryCover k κ E c₂ j₂ x₂ sigma sigma' V B₂ y₂ rfl hS₂ hx₂ hκ₂ hb₂ hc₂
    let marking₂ := data₂.marking
    let z₂ := marking₂.point
    let hz₂ := marking₂.overArithmetic
    let hp₂ := marking₂.overGeometric
    let hY₂ := marking₂.galois
    let d₂ := marking₂.deck
    let hd₂ := marking₂.deckFormula
    have hboundary₁ := tameMarked_finiteBoundaryStabilizers
      k κ E c₁ j₁ Ω₁ Q₁ sigma sigma' U B₁ hY₁ z₁ hp₁ q₁ d₁ hd₁
    have hboundary₂ := tameMarked_finiteBoundaryStabilizers
      k κ E c₂ j₂ Ω₂ Q₂ sigma sigma' V B₂ hY₂ z₂ hp₂ q₂ d₂ hd₂
    let : IsGalois Y₁ := hY₁
    let : IsGalois Y₂ := hY₂
    let : IsIntegral Y₁.left := isIntegral_left_of_isConnected_finiteEtale Y₁
    let : IsIntegral Y₂.left := isIntegral_left_of_isConnected_finiteEtale Y₂
    have hxz₁ : (z₁ ≫ p₁) ≫ Limits.pullback.snd b f₁ = x₁ :=
      congrArg (fun t => t ≫ Limits.pullback.snd b f₁) hp₁
    have hxz₂ : (z₂ ≫ p₂) ≫ Limits.pullback.snd b f₂ = x₂ :=
      congrArg (fun t => t ≫ Limits.pullback.snd b f₂) hp₂
    let ψ := Spec.algebraMap E κ
    let : IsIntegral W₁.left := data₁.arithmeticGeometry.1
    let : IsIntegral W₂.left := data₂.arithmeticGeometry.1
    let : CompactSpace W₁.left := data₁.arithmeticGeometry.2.1
    let : CompactSpace W₂.left := data₂.arithmeticGeometry.2.1
    let : QuasiSeparatedSpace W₁.left := data₁.arithmeticGeometry.2.2
    let : QuasiSeparatedSpace W₂.left := data₂.arithmeticGeometry.2.2
    have coordinates₁ := finiteStageTopPrimaryCoordinates
      k κ E c₁ j₁ x₁ sigma sigma' U B₁ z₁ hz₁ hxz₁ ℓ hℓ
    have coordinates₂ := finiteStageTopPrimaryCoordinates
      k κ E c₂ j₂ x₂ sigma sigma' V B₂ z₂ hz₂ hxz₂ ℓ hℓ
    let K₁ := coordinates₁.val
    let K₂ := coordinates₂.val
    have hK₁ := coordinates₁.property
    have hK₂ := coordinates₂.property
    let yW₁ := z₁ ≫ Limits.pullback.snd ψ w₁
    let yW₂ := z₂ ≫ Limits.pullback.snd ψ w₂
    let t₁ := finiteStageCoverTameRepresentative k κ E c₁ j₁ x₁ sigma sigma' U B₁ yW₁ hz₁
    let t₂ := finiteStageCoverTameRepresentative k κ E c₂ j₂ x₂ sigma sigma' V B₂ yW₂ hz₂
    let e₁ := arithmeticConstantFieldComparisonOverE k E κ f₁ x₁
    let e₂ := arithmeticConstantFieldComparisonOverE k E κ f₂ x₂
    let res : Gal(κ/E) →* Gal(κ/k) := AlgEquiv.restrictScalarsHom k
    have hres : Function.Injective res := AlgEquiv.restrictScalarsHom_injective k
    have comparison := matchedTopCoverGeometricPrimaryEquiv
      sigma sigma' π₁ π₂ e he U ℓ E κ (W₁ := W₁.left) (W₂ := W₂.left) w₁ w₂ z₁ z₂ t₁ t₂
      (finiteStageCoverTameRepresentative_range k κ E c₁ j₁ x₁ sigma sigma' U B₁ yW₁ hz₁)
      (finiteStageCoverTameRepresentative_range k κ E c₂ j₂ x₂ sigma sigma' V B₂ yW₂ hz₂)
      res hres e₁ e₂
      (finiteStageCoverTameRepresentative_label k κ E c₁ j₁ x₁ sigma sigma' U B₁ yW₁ hz₁)
      (finiteStageCoverTameRepresentative_label k κ E c₂ j₂ x₂ sigma sigma' V B₂ yW₂ hz₂)
      K₁ K₂ hK₁.1 hK₂.1 hs hm
    let A := comparison.val
    have hA := comparison.property
    let G₁ := geometricPrimaryArithmeticKernelEquiv E κ (X := W₁.left) w₁ z₁ ℓ
    let G₂ := geometricPrimaryArithmeticKernelEquiv E κ (X := W₂.left) w₂ z₂ ℓ
    let fz₁ := pointedGeometricTameArithmeticProjection k κ c₁ j₁ (z₁ ≫ p₁) x₁ hxz₁
    let fz₂ := pointedGeometricTameArithmeticProjection k κ c₂ j₂ (z₂ ≫ p₂) x₂ hxz₂
    have hsurj₁ := pointedTopCoverDeckProjection_surjective k κ c₁ j₁
      (z₁ ≫ p₁) x₁ hxz₁ sigma sigma' U
    have hsurj₂ := pointedTopCoverDeckProjection_surjective k κ c₂ j₂
      (z₂ ≫ p₂) x₂ hxz₂ sigma sigma' V
    have hd₁' := topCoverDeckFieldFormula_at_lift k κ c₁ j₁ x₁ sigma sigma' U Y₁ hY₁ z₁
      y₁ hp₁ rfl d₁ hd₁
    have hd₂' := topCoverDeckFieldFormula_at_lift k κ c₂ j₂ x₂ sigma sigma' V Y₂ hY₂ z₂
      y₂ hp₂ rfl d₂ hd₂
    let J₁ := G₁.trans K₁
    let J₂ := G₂.trans K₂
    have deckComparison := exists_matchedPointedDeckActions Y₁ hY₁ Y₂ hY₂ z₁ z₂
      sigma sigma' π₁ π₂ U V fz₁.toMonoidHom fz₂.toMonoidHom ℓ δ.toMulEquiv J₁ J₂
    have liftedDeck := deckComparison hK₁.2 hK₂.2 hsurj₁ hsurj₂
    have labeledDeck := liftedDeck d₁ d₂
    have firstDeckFormula := labeledDeck hd₁'
    have deckFormulas := firstDeckFormula hd₂'
    have hdeck := deckFormulas A hA.2
    clear deckFormulas firstDeckFormula labeledDeck liftedDeck deckComparison
      hsurj₁ hsurj₂ hd₁' hd₂' fz₁ fz₂ J₁ J₂ G₁ G₂
    let : IsIntegral (Limits.pullback (Spec.algebraMap E κ) w₁ : Scheme) :=
      isIntegral_left_of_isConnected_finiteEtale Y₁
    let : IsIntegral (Limits.pullback (Spec.algebraMap E κ) w₂ : Scheme) :=
      isIntegral_left_of_isConnected_finiteEtale Y₂
    let compact₁ : CompactSpace (Limits.pullback (Spec.algebraMap E κ) w₁ : Scheme) := inferInstance
    let compact₂ : CompactSpace (Limits.pullback (Spec.algebraMap E κ) w₂ : Scheme) := inferInstance
    let : CompactSpace Y₁.left := compact₁
    let : CompactSpace Y₂.left := compact₂
    let inertia₁ (s : GeometricBoundaryPoint k κ c₁ j₁) : Subgroup A₁ := I₁ s
    let inertia₂ (s : GeometricBoundaryPoint k κ c₂ j₂) : Subgroup A₂ := I₂ s
    let : @IsScalarTower E κ Ω₁
        (inferInstance : Algebra E κ).toSMul (inferInstance : Algebra κ Ω₁).toSMul
        (inferInstance : Algebra E.toSubalgebra Ω₁).toSMul :=
      IsScalarTower.subalgebra k κ Ω₁ E.toSubalgebra
    let : @IsScalarTower E κ Ω₂
        (inferInstance : Algebra E κ).toSMul (inferInstance : Algebra κ Ω₂).toSMul
        (inferInstance : Algebra E.toSubalgebra Ω₂).toSMul :=
      IsScalarTower.subalgebra k κ Ω₂ E.toSubalgebra
    have boundaryComparison := exists_matchedBoundaryCharts_of_literalPullbacks k E κ
      (W₁ := W₁.left) (W₂ := W₂.left) (X₁ := Xg₁) (X₂ := Xg₂)
      w₁ w₂ p₁ p₂ (etale₁ := Y₁.prop) (etale₂ := Y₂.prop) hY₁ hY₂ S₁ S₂
      (Ω₁ := Ω₁) (Ω₂ := Ω₂) δ.toMulEquiv
      (G₁ := A₁) (G₂ := A₂) inertia₁ inertia₂ q₁ q₂
    have atModels := @boundaryComparison data₁.compactification data₂.compactification
    have atDecks := @atModels d₁ d₂
    have firstCyclic := atDecks (by exact hboundary₁.1)
    have atCyclic := firstCyclic (by exact hboundary₂.1)
    have atPoints := @atCyclic z₁ z₂ B₁.point B₂.point hz₁ hz₂ data₁.fields data₂.fields ℓ
      (inferInstance : Fact ℓ.Prime) hℓE hℓκ A hA.1
    have withInertia := @atPoints hdeck
    have firstSide := withInertia (by exact hboundary₁.2)
    exact firstSide (by exact hboundary₂.2)

end EtaleFundamentalGroups.Tame
