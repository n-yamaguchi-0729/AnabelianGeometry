module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicMarkedOriginalCharacters
public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicNativeArithmeticPoints
public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicNativeGeometricPoints
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SplitCyclicGlobalLabels
public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicSelectedPlaces
public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicMarkedRecoveryAssembly
public import Nyll.AnabelianGeometry.KummerTheory.SharedCyclicGeometricModelPoint
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.OriginalCyclicBoundaryUnit
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.MatchedCyclicTranslatedDecomposition
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.NativeCyclicRawPeripheralConsumer
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ConnectedCoverModelDecomposition
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.NativeCyclicRawInertiaRepresentative
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.NativeCyclicBasePrimePeripheral
public import Nyll.AnabelianGeometry.KummerTheory.NativeCyclicLabelOrders
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.OriginalCoverBaseInertiaParameter
public import Nyll.EtaleFundamentalGroups.Inertia.MarkedCoverPlacePrimeLifts
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedCoverInertiaUnit
public import Nyll.EtaleFundamentalGroups.Inertia.MarkedCoverRamification
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.NativeCyclicArithmeticLiftField
public import Nyll.EtaleFundamentalGroups.GeometricFiber.NativeCyclicDecompositionRepointing
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SharedConnectedCoverModelDecomposition

/-! # The actual matched cyclic covers used in reconstruction -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open AlgebraicCurve AlgebraicCurve.RationalFunctionField AlgebraicCurve.CurveModel.OpenKummer
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.WeightFiltration
open AnabelianGeometry.ArithmeticIsomorphisms
open AnabelianGeometry.GeometricFundamentalGroup
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open SchemeTheory
open scoped RatFunc Pointwise

namespace AnabelianGeometry.KummerTheory

attribute [local instance] Classical.decEq Classical.propDecidable
  MvPolynomial.gradedAlgebra Polynomial.algebra projectiveSpace_isIntegral
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  normalizationCommAlgGaloisAction
  rationalConfigurationOriginalFieldAlgebra rationalConfigurationOriginalConstantAlgebra
  rationalConfigurationOriginalFieldExtensionAlgebra placeBaseAmbientAlgebra placeBaseAmbientTower
  placeConstantAmbientTower absolutePlaceNormalizationAction
  Place.instIsFractionRingIntegralClosureAt Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  extendingPlaceAmbientAlgebra extendingPlaceAmbientTower
  Place.placeOfPrimeAlgebra Place.placeOfPrimeIsScalarTower
  Place.placeOfPrimeIsLocalization finiteNormalizationPlaceAmbientTower

local instance splitCompleteGeometricOpen
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show originalFieldGeometricScheme k κ s ⟶
      (projectiveLineRatFuncModel κ).C from rationalConfigurationBaseChangeChart k κ s) :=
  rationalConfigurationBaseChangeChart_isOpenImmersion k κ s

local instance compactSplitCompleteKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- The pointed deck quotient is restriction to the original covering
field when the fiber embedding is the specified common ambient map. -/
theorem nativeCyclicDeck_restriction_of_embedding
    {Y : Scheme} [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
    (Ω : Type) [Field Ω] [IsSepClosed Ω]
    [Algebra Y.functionField Ω] [IsSepClosure Y.functionField Ω]
    (G : FiniteEtale Y) (hg : IsGalois G)
    (v : (fiber (Y.genericExtensionMorphism Ω)).obj G) :
    let : IsGalois G := hg
    let : IsIntegral G.left := isIntegral_left_of_isConnected_finiteEtale G
    let : Algebra Y.functionField G.left.functionField := finiteEtaleFunctionFieldAlgebra G
    let : FiniteDimensional Y.functionField G.left.functionField :=
      finiteDimensional_functionField_of_finiteEtale_isConnected G
    let : _root_.IsGalois Y.functionField G.left.functionField :=
      isGalois_functionField_of_isGalois_finiteEtale G hg
    ∀ [Algebra G.left.functionField Ω] [IsScalarTower Y.functionField G.left.functionField Ω],
      (finiteEtaleFiberPointFunctionFieldAlgHom G v).toRingHom = algebraMap G.left.functionField Ω →
      (finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
        (Y.genericExtensionMorphism Ω) G hg v).comp
        (absoluteGenericGaloisToFundamentalGroup Y Ω) =
          AlgEquiv.restrictNormalHom (F := Y.functionField) (K₁ := Ω) G.left.functionField := by
  intro galG intG algG finG fieldGalG ambient tower hmap
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro x
  apply (algebraMap G.left.functionField Ω).injective
  have h := pointedFunctionFieldDeck_absolute_apply G hg v σ x
  change (finiteEtaleFiberPointFunctionFieldAlgHom G v).toRingHom _ =
    σ ((finiteEtaleFiberPointFunctionFieldAlgHom G v).toRingHom x) at h
  rw [hmap] at h
  exact h.trans (AlgEquiv.restrictNormal_commutes σ G.left.functionField x).symm

/-- The rational covering-field chart supplies the curve structure
over the same constants. -/
theorem nativeCyclic_isCurveOver_of_coverChart
    {κ L : Type} [Field κ] [PerfectField κ] [Field L] [Algebra κ L]
    (C : RatFunc κ ≃ₐ[κ] L) : IsCurveOver κ L := by
  let M := (projectiveLineRatFuncModel κ).reparametrizeField C
  exact isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
    M.toBase M.ffEquiv M.ffEquiv_algebraMap

/-- A connected cover and its base form the ambient field tower at
compatible generic points. -/
theorem finiteEtale_ambientTower_of_point {X : Scheme} [IsIntegral X] [IsNormalIntegral X]
    (W : FiniteEtale X) [IsConnected W] (Ω : Type) [Field Ω] [Algebra X.functionField Ω] :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    ∀ [Algebra W.left.functionField Ω],
      W.left.genericExtensionMorphism Ω ≫ W.hom = X.genericExtensionMorphism Ω →
        IsScalarTower X.functionField W.left.functionField Ω := by
  intro integral alg ambient h
  exact IsScalarTower.of_algebraMap_eq'
    (ambientMap_comp_of_genericExtensionMorphism (X := X) (Y := W.left) W.hom
      (finiteEtale_hom_denseRange_of_isConnected W) Ω h).symm

/-- The embedding selected by a cover fiber point supplies the ambient
tower and the equality of generic points for that same embedding. -/
theorem finiteEtale_ambientPoint_of_fiberAlgebra
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (W : FiniteEtale X) [IsConnected W] (Ω : Type) [Field Ω]
    [Algebra X.functionField Ω] [IsSepClosed Ω]
    (v : (fiber (X.genericExtensionMorphism Ω)).obj W) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    ∀ [ambient : Algebra W.left.functionField Ω],
      finiteEtaleFiberPointFunctionFieldAlgebra W v = ambient →
      IsScalarTower X.functionField W.left.functionField Ω ∧
        W.left.genericExtensionMorphism Ω ≫ W.hom = X.genericExtensionMorphism Ω := by
  intro integral alg ambient h
  subst ambient
  let : Algebra W.left.functionField Ω := finiteEtaleFiberPointFunctionFieldAlgebra W v
  let : IsScalarTower X.functionField W.left.functionField Ω :=
    finiteEtaleFiberPointFunctionFieldIsScalarTower W v
  exact ⟨inferInstance, genericExtensionMorphism_comp_of_ambientMap (X := X) (Y := W.left)
    W.hom (finiteEtale_hom_denseRange_of_isConnected W) Ω
    (IsScalarTower.algebraMap_eq X.functionField W.left.functionField Ω).symm⟩

/-- Restriction along an ambient tower preserves the chosen separable closure
when the cover function field has characteristic zero. -/
theorem isSepClosure_of_algebraicAmbientTower
    {k F L Ω : Type} [Field k] [CharZero k] [Field F] [Field L] [Field Ω]
    [Algebra k L] [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    [IsAlgClosure F Ω] : IsSepClosure L Ω := by
  let : CharZero L := Algebra.charZero_of_charZero (R := k) (A := L)
  let : IsAlgClosure L Ω := ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) L⟩
  infer_instance

private theorem primeContraction_congr_ambient
    {A L Ω : Type} [CommRing A] [Field L] [Field Ω] [Algebra A L] [Algebra A Ω]
    (j j' : Algebra L Ω) (h : j = j')
    (t : letI := j; IsScalarTower A L Ω) (t' : letI := j'; IsScalarTower A L Ω)
    (Q : Ideal (integralClosure A Ω)) :
    (letI := j; letI := t; absoluteNormalizationPrimeContraction (L := L) Q) =
      (letI := j'; letI := t'; absoluteNormalizationPrimeContraction (L := L) Q) := by
  subst j'
  rfl

/-- A tracked prime contracts by the embedding of the original fiber point.
Rebasing its generic lift leaves the contraction unchanged. -/
theorem nativeCyclic_rebasedPrimeContraction
    {k Ω : Type} [Field k] [Field Ω] [IsSepClosed Ω]
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    [Algebra k U.functionField] [Algebra U.functionField Ω]
    (G : FiniteEtale U) [IsConnected G]
    (v : (fiber (U.genericExtensionMorphism Ω)).obj G)
    (w : Place k U.functionField)
    [Algebra w.toValuationSubring Ω] [IsScalarTower w.toValuationSubring U.functionField Ω] :
    let : IsIntegral G.left := isIntegral_left_of_isConnected_finiteEtale G
    let F := U.functionField
    let L := G.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra G
    ∀ [ambient : Algebra L Ω] [tower : IsScalarTower w.toValuationSubring L Ω],
      finiteEtaleFiberPointFunctionFieldAlgebra G v = ambient →
      ∀ (Q : Ideal (integralClosure w.toValuationSubring Ω)),
      let h : ξ F Ω ≫ U.genericExtensionMorphism F = U.genericExtensionMorphism Ω := by
        simp only [Scheme.genericExtensionMorphism]
        rw [← Spec.map_comp_assoc]
        congr 1
      let g := genericPointLiftRebase h G
        (fiberObjEquivHom (ξ F Ω ≫ U.genericExtensionMorphism F) G
          ((absoluteGenericFiberIso U Ω).inv.app G v))
      let j := finiteEtaleGenericHomFunctionFieldAlgHom G g
      let : Algebra L Ω := j.toRingHom.toAlgebra
      let : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq (fun z => (j.commutes z).symm)
      let : IsScalarTower w.toValuationSubring L Ω := IsScalarTower.to₁₃₄ _ F L Ω
      absoluteNormalizationPrimeContraction (L := L) Q =
        @absoluteNormalizationPrimeContraction _ L Ω _ _ _ _ _ ambient tower Q := by
  intro integral F L alg ambient tower hAmbient Q h g j lifted baseTower placeTower
  have hLift : g = fiberObjEquivHom (U.genericExtensionMorphism Ω) G v :=
    genericPointLiftRebase_absoluteGenericFiberIso Ω h G v
  have hAlg : lifted = finiteEtaleFiberPointFunctionFieldAlgebra G v :=
    congrArg (fun f => (finiteEtaleGenericHomFunctionFieldAlgHom G f).toRingHom.toAlgebra) hLift
  exact primeContraction_congr_ambient lifted ambient (hAlg.trans hAmbient) placeTower tower Q

/-- A matched pair of actual geometric cover places has absolute lifts
whose retained images differ by the specified geometric conjugator. -/
theorem nativeCyclic_primeLifts_of_fixedMatching
    {k Ω₁ Ω₂ : Type} [Field k] [IsAlgClosed k] [Field Ω₁] [Field Ω₂]
    {U₁ U₂ : Scheme} [IsIntegral U₁] [IsIntegral U₂]
    [IsNormalIntegral U₁] [IsNormalIntegral U₂]
    [IsLocallyNoetherian U₁] [IsLocallyNoetherian U₂]
    [Algebra k U₁.functionField] [Algebra k U₂.functionField]
    [IsCurveOver k U₁.functionField] [IsCurveOver k U₂.functionField]
    [Algebra U₁.functionField Ω₁] [Algebra U₂.functionField Ω₂]
    [IsSepClosure U₁.functionField Ω₁] [IsSepClosure U₂.functionField Ω₂]
    [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (G₁ : FiniteEtale U₁) (G₂ : FiniteEtale U₂) (g₁ : IsGalois G₁) (g₂ : IsGalois G₂)
    (v₁ : (fiber (U₁.genericExtensionMorphism Ω₁)).obj G₁)
    (v₂ : (fiber (U₂.genericExtensionMorphism Ω₂)).obj G₂)
    {H₁ H₂ R : Type*} [Group H₁] [Group H₂] [CommGroup R]
    (m₁ : π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) →* H₁)
    (m₂ : π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) →* H₂)
    (c₁ : π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) → R)
    (c₂ : π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) → R)
    (e : H₁ ≃* H₂) (power : R ≃* R)
    (W₁ : Place k U₁.functionField) (W₂ : Place k U₂.functionField)
    [Algebra W₁.toValuationSubring Ω₁] [Algebra W₂.toValuationSubring Ω₂]
    [IsScalarTower W₁.toValuationSubring U₁.functionField Ω₁]
    [IsScalarTower W₂.toValuationSubring U₂.functionField Ω₂]
    (Q₁ : Ideal (integralClosure W₁.toValuationSubring Ω₁)) [Q₁.IsPrime]
    (Q₂ : Ideal (integralClosure W₂.toValuationSubring Ω₂)) [Q₂.IsPrime]
    (δ : H₂) :
    let : IsGalois G₁ := g₁
    let : IsGalois G₂ := g₂
    let : IsIntegral G₁.left := isIntegral_left_of_isConnected_finiteEtale G₁
    let : IsIntegral G₂.left := isIntegral_left_of_isConnected_finiteEtale G₂
    let F₁ := U₁.functionField
    let F₂ := U₂.functionField
    let L₁ := G₁.left.functionField
    let L₂ := G₂.left.functionField
    let : Algebra F₁ L₁ := finiteEtaleFunctionFieldAlgebra G₁
    let : Algebra F₂ L₂ := finiteEtaleFunctionFieldAlgebra G₂
    let : Algebra k L₁ := ((algebraMap F₁ L₁).comp (algebraMap k F₁)).toAlgebra
    let : Algebra k L₂ := ((algebraMap F₂ L₂).comp (algebraMap k F₂)).toAlgebra
    let : IsScalarTower k F₁ L₁ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower k F₂ L₂ := IsScalarTower.of_algebraMap_eq' rfl
    let : FiniteDimensional F₁ L₁ := finiteDimensional_functionField_of_finiteEtale_isConnected G₁
    let : FiniteDimensional F₂ L₂ := finiteDimensional_functionField_of_finiteEtale_isConnected G₂
    let : _root_.IsGalois F₁ L₁ := isGalois_functionField_of_isGalois_finiteEtale G₁ g₁
    let : _root_.IsGalois F₂ L₂ := isGalois_functionField_of_isGalois_finiteEtale G₂ g₂
    let a₁ := absoluteGenericGaloisToFundamentalGroup U₁ Ω₁
    let a₂ := absoluteGenericGaloisToFundamentalGroup U₂ Ω₂
    let mAbs₁ := m₁.comp a₁
    let mAbs₂ := m₂.comp a₂
    ∀ [ambient₁ : Algebra L₁ Ω₁] [ambient₂ : Algebra L₂ Ω₂]
      [IsScalarTower F₁ L₁ Ω₁] [IsScalarTower F₂ L₂ Ω₂]
      (_hΩ₁ : finiteEtaleFiberPointFunctionFieldAlgebra G₁ v₁ = ambient₁)
      (_hΩ₂ : finiteEtaleFiberPointFunctionFieldAlgebra G₂ v₂ = ambient₂)
      (_hSurj₁ : Function.Surjective mAbs₁) (_hSurj₂ : Function.Surjective mAbs₂)
      (matchPlaces : Place.galoisPlaceFiber (L := L₁) W₁ ≃ Place.galoisPlaceFiber (L := L₂) W₂),
      MarkedPointedCoverPlaceFiberWithFixedMatching Ω₁ Ω₂ G₁ G₂ R v₁ v₂ m₁ m₂
        c₁ c₂ e power W₁ W₂ Q₁ Q₂ δ matchPlaces →
      ∀ w : Place.galoisPlaceFiber (L := L₁) W₁,
        let : IsScalarTower W₁.toValuationSubring L₁ Ω₁ := IsScalarTower.to₁₃₄ _ F₁ _ _
        let : IsScalarTower W₂.toValuationSubring L₂ Ω₂ := IsScalarTower.to₁₃₄ _ F₂ _ _
        ∃ (_μ : Gal(L₁/F₁) ≃* Gal(L₂/F₂)) (σ₁ : Gal(Ω₁/F₁)) (σ₂ : Gal(Ω₂/F₂)),
          mAbs₂ σ₂ = e (mAbs₁ σ₁) * δ⁻¹ ∧
          (Place.fiberCenter L₁ W₁ w.property).asIdeal =
            absoluteNormalizationPrimeContraction (L := L₁) (σ₁ • Q₁) ∧
          (Place.fiberCenter L₂ W₂ (matchPlaces w).property).asIdeal =
            absoluteNormalizationPrimeContraction (L := L₂) (σ₂ • Q₂) := by
  intro gal₁ gal₂ int₁ int₂ F₁ F₂ L₁ L₂ alg₁ alg₂ const₁ const₂ constTower₁ constTower₂
    fin₁ fin₂ fldGal₁ fldGal₂ a₁ a₂ mAbs₁ mAbs₂ ambient₁ ambient₂ tower₁ tower₂
    hΩ₁ hΩ₂ hSurj₁ hSurj₂ matchPlaces hTrack w placeTower₁ placeTower₂
  obtain ⟨_, _, _, _, ρ₁, ρ₂, μ, hρ₁, hρ₂, _, _, _, _,
    P₁, P₂, hP₁, hP₂, tPlace, htAction, _, hSame⟩ := hTrack
  have htPlace : tPlace = matchPlaces := eq_of_heq hSame
  rw [htPlace] at htAction
  have hMap₁ :=
    (RingHom.algebraMap_toAlgebra
      (finiteEtaleFiberPointFunctionFieldAlgHom G₁ v₁).toRingHom).symm.trans
      (congrArg (fun A : Algebra L₁ Ω₁ => A.algebraMap) hΩ₁)
  have hMap₂ :=
    (RingHom.algebraMap_toAlgebra
      (finiteEtaleFiberPointFunctionFieldAlgHom G₂ v₂).toRingHom).symm.trans
      (congrArg (fun A : Algebra L₂ Ω₂ => A.algebraMap) hΩ₂)
  have hCom₁ := (congrArg (fun h => h.comp a₁) hρ₁).trans
    (nativeCyclicDeck_restriction_of_embedding Ω₁ G₁ g₁ v₁ hMap₁)
  have hCom₂ := (congrArg (fun h => h.comp a₂) hρ₂).trans
    (nativeCyclicDeck_restriction_of_embedding Ω₂ G₂ g₂ v₂ hMap₂)
  have hρSurj₁ : Function.Surjective ρ₁ := by
    intro γ
    obtain ⟨g, hg⟩ := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_surjective
      (U₁.genericExtensionMorphism Ω₁) G₁ g₁ v₁ γ
    exact ⟨m₁ g, (DFunLike.congr_fun hρ₁ g).trans hg⟩
  have hρSurj₂ : Function.Surjective ρ₂ := by
    intro γ
    obtain ⟨g, hg⟩ := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_surjective
      (U₂.genericExtensionMorphism Ω₂) G₂ g₂ v₂ γ
    exact ⟨m₂ g, (DFunLike.congr_fun hρ₂ g).trans hg⟩
  have hNativeP₁ := hP₁.trans (nativeCyclic_rebasedPrimeContraction G₁ v₁ W₁ hΩ₁ Q₁)
  have hNativeP₂ := hP₂.trans (nativeCyclic_rebasedPrimeContraction G₂ v₂ W₂ hΩ₂ Q₂)
  let liftPrimes :=
    markedNormalizationPlaceFiber_exists_primeLifts (L₁ := L₁) (L₂ := L₂) W₁ W₂ Q₁ Q₂
  let liftGroups := liftPrimes P₁ P₂ hNativeP₁ hNativeP₂ mAbs₁ mAbs₂ hSurj₁ hSurj₂
  let liftDeck := liftGroups ρ₁ ρ₂ hρSurj₁ hρSurj₂ hCom₁ hCom₂
  let liftMatching := liftDeck e δ matchPlaces htAction
  obtain ⟨σ₁, σ₂, hσ, hCenter₁, hCenter₂⟩ := liftMatching w
  exact ⟨μ, σ₁, σ₂, hσ, hCenter₁, hCenter₂⟩

/-- The arithmetic lifts and geometric places of the same pair of
normalized cyclic covers, with their literal local matching witnesses. -/
def MatchedCyclicCovers
    (k κ Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s t : Finset (Projectivization k (k × k)))
    (τ : s ≃ t) (a b c : s)
    (p r : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity k (p ^ r)]
    (result : Prop → Prop → ℤ_[p]ˣ → Prop) : Prop :=
    let n : ℕ+ := ⟨p ^ r, pow_pos (Fact.out : p.Prime).pos _⟩
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s n n.pos
    let : Algebra (originalFieldGeometricScheme k κ t).functionField Ω :=
      rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω t n n.pos
    let : IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationCyclicBaseAmbient_isAlgClosure k κ Ω s n n.pos
    let : IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω :=
      rationalConfigurationCyclicBaseAmbient_isAlgClosure k κ Ω t n n.pos
    ∀ (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω p ≃ₜ*
        rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω p)
      (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω p (Φ γ) =
        rationalConfigurationRetainedProjection k κ s Ω p γ),
    let I := {d : s // d ≠ b}
    let r₁ : I → k := fun d => crossRatio a.val b.val c.val d.val.val
    let roots := (primeToRootsSystem κ κ).inverseLimit
    let Z := roots ⧸ proCResidualCore (FiniteGroupClass.pGroup p) roots
    let R := rootsOfUnity (n : ℕ) κ
    let : TopologicalSpace R := ⊥
    let X₁ := (rationalConfigurationOpen s : Scheme)
    let X₂ := (rationalConfigurationOpen t : Scheme)
    let Y₁ := originalFieldGeometricScheme k κ s
    let Y₂ := originalFieldGeometricScheme k κ t
    let F₁ := (rationalConfigurationOpen s).ι ≫ π k 1
    let F₂ := (rationalConfigurationOpen t).ι ≫ π k 1
    let M := projectiveLineRatFuncModel κ
    let M₀ := projectiveLineRatFuncModel k
    let yA₁ := rationalConfigurationArithmeticBasePoint k κ s Ω
    let yA₂ := rationalConfigurationArithmeticBasePoint k κ t Ω
    let πA₁ := rationalConfigurationArithmeticProjection k κ s Ω
    let πA₂ := rationalConfigurationArithmeticProjection k κ t Ω
    let j₁ := rationalConfigurationBaseChangeChart k κ s
    let j₂ := rationalConfigurationBaseChangeChart k κ t
    let hj₁ := rationalConfigurationBaseChangeChart_denseRange k κ s
    let hj₂ := rationalConfigurationBaseChangeChart_denseRange k κ t
    ∀ (u₁ : Pic0.openKummerUnits k (RatFunc k)
        (M₀.openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
      (u₂ : Pic0.openKummerUnits k (RatFunc k)
        (M₀.openBoundaryPlaces (rationalConfigurationOpen t).ι) n)
      (w₁ : Pic0.openKummerUnits κ (RatFunc κ) (M.openBoundaryPlaces j₁) n)
      (w₂ : Pic0.openKummerUnits κ (RatFunc κ) (M.openBoundaryPlaces j₂) n),
    let A₁ := rationalConfigurationArithmeticCyclicCover k s n u₁
    let A₂ := rationalConfigurationArithmeticCyclicCover k t n u₂
    ∀ (χ₁ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω p →ₜ* R)
      (χ₂ : rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω p →ₜ* R)
      (T₁ : Torsor R ((fiber yA₁).obj A₁)) (T₂ : Torsor R ((fiber yA₂).obj A₂))
      (_hact₁ : ∀ (g : π₁ᵉᵗ(yA₁)) (z : (fiber yA₁).obj A₁),
        g • z = T₁.toMulAction.toSMul.smul (χ₁ (arithmeticProPMetabelianMk p πA₁ g)) z)
      (_hact₂ : ∀ (g : π₁ᵉᵗ(yA₂)) (z : (fiber yA₂).obj A₂),
        g • z = T₂.toMulAction.toSMul.smul (χ₂ (arithmeticProPMetabelianMk p πA₂ g)) z)
      (e : Multiplicative ℤ_[p] ≃ₜ* Z) (u : ℤ_[p]ˣ)
      (_hμ : ∀ d : s, RationalConfigurationBoundaryUnit k κ s t Ω Ω p Φ hΦ
        (rationalConfigurationBoundaryPlace k κ s d)
        (rationalConfigurationBoundaryPlace k κ t (τ d)) e u)
      (_hχ : ∀ g, χ₂ (Φ g) = χ₁ g ^ ((u : ℤ_[p]).toZModPow r).val)
      (S T : Finset (Projectivization k (k × k)))
      (J₁ : A₁.left ≅ (rationalConfigurationOpen S : Scheme))
      (J₂ : A₂.left ≅ (rationalConfigurationOpen T : Scheme))
      (_hJ₁ : J₁.hom ≫ (rationalConfigurationOpen S).ι ≫ π k 1 = A₁.hom ≫ F₁)
      (_hJ₂ : J₂.hom ≫ (rationalConfigurationOpen T).ι ≫ π k 1 = A₂.hom ≫ F₂),
    let : IsConnected A₁ := finiteEtale_isConnected_of_leftIso A₁ J₁
    let : IsConnected A₂ := finiteEtale_isConnected_of_leftIso A₂ J₂
    let : IsIntegral A₁.left := isIntegral_left_of_isConnected_finiteEtale A₁
    let : IsIntegral A₂.left := isIntegral_left_of_isConnected_finiteEtale A₂
    let i₁ := J₁.hom ≫ (rationalConfigurationOpen S).ι
    let i₂ := J₂.hom ≫ (rationalConfigurationOpen T).ι
    let C₀₁ := M₀.ffEquiv.trans i₁.functionFieldRingEquivOfIsOpenImmersion
    let C₀₂ := M₀.ffEquiv.trans i₂.functionFieldRingEquivOfIsOpenImmersion
    let : Algebra A₁.left.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C₀₁
    let : Algebra A₂.left.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C₀₂
    let : Algebra X₁.functionField A₁.left.functionField := finiteEtaleFunctionFieldAlgebra A₁
    let : Algebra X₂.functionField A₂.left.functionField := finiteEtaleFunctionFieldAlgebra A₂
    let x₁ := A₁.left.genericExtensionMorphism Ω
    let x₂ := A₂.left.genericExtensionMorphism Ω
    let ϕ := Spec.map (CommRingCat.ofHom (algebraMap k κ))
    let b₁ : Y₁ ⟶ X₁ := pullback.snd ϕ F₁
    let b₂ : Y₂ ⟶ X₂ := pullback.snd ϕ F₂
    let hUnit := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero : ((n : ℕ) : κ) ≠ 0)
    let G₁ := M.openKummerCover (M.openBoundaryPlaces j₁) n hUnit w₁ j₁ hj₁
      (M.place_not_mem_openBoundaryPlaces j₁)
    let G₂ := M.openKummerCover (M.openBoundaryPlaces j₂) n hUnit w₂ j₂ hj₂
      (M.place_not_mem_openBoundaryPlaces j₂)
    ∀ (_hPower₁ : ∀ z, C₀₁.symm (algebraMap X₁.functionField A₁.left.functionField
          (rationalConfigurationArithmeticFunctionFieldEquiv k s z)) = ratFuncPowerHom k n n.pos z)
      (_hPower₂ : ∀ z, C₀₂.symm (algebraMap X₂.functionField A₂.left.functionField
          (rationalConfigurationArithmeticFunctionFieldEquiv k t z)) = ratFuncPowerHom k n n.pos z)
      (hx₁ : x₁ ≫ A₁.hom = yA₁) (hx₂ : x₂ ≫ A₂.hom = yA₂)
      (E₁ E₂ : Finset k) (_hS : ∀ z : k, affinePoint z ∈ S ↔ z ∈ E₁)
      (_hroots₁ : ∀ z : E₁, ∃ i : I, z.val ^ (n : ℕ) = r₁ i)
      (Jg₁ : G₁ ≅ (FiniteEtale.pullback b₁).obj A₁)
      (Jg₂ : G₂ ≅ (FiniteEtale.pullback b₂).obj A₂)
      (hg₁ : IsGalois G₁) (hg₂ : IsGalois G₂),
    let : IsGalois G₁ := hg₁
    let : IsGalois G₂ := hg₂
    let : IsIntegral G₁.left := isIntegral_left_of_isConnected_finiteEtale G₁
    let : IsIntegral G₂.left := isIntegral_left_of_isConnected_finiteEtale G₂
    let : Algebra Y₁.functionField G₁.left.functionField := finiteEtaleFunctionFieldAlgebra G₁
    let : Algebra Y₂.functionField G₂.left.functionField := finiteEtaleFunctionFieldAlgebra G₂
    let : Algebra κ G₁.left.functionField :=
      ((algebraMap Y₁.functionField G₁.left.functionField).comp
        (algebraMap κ Y₁.functionField)).toAlgebra
    let : Algebra κ G₂.left.functionField :=
      ((algebraMap Y₂.functionField G₂.left.functionField).comp
        (algebraMap κ Y₂.functionField)).toAlgebra
    let : IsScalarTower κ Y₁.functionField G₁.left.functionField :=
      IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower κ Y₂.functionField G₂.left.functionField :=
      IsScalarTower.of_algebraMap_eq' rfl
    let : FiniteDimensional Y₁.functionField G₁.left.functionField :=
      finiteDimensional_functionField_of_finiteEtale_isConnected G₁
    let : FiniteDimensional Y₂.functionField G₂.left.functionField :=
      finiteDimensional_functionField_of_finiteEtale_isConnected G₂
    let : _root_.IsGalois Y₁.functionField G₁.left.functionField :=
      isGalois_functionField_of_isGalois_finiteEtale G₁ hg₁
    let : _root_.IsGalois Y₂.functionField G₂.left.functionField :=
      isGalois_functionField_of_isGalois_finiteEtale G₂ hg₂
    let : Algebra X₁.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let : Algebra X₂.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ t Ω
    let q₁ : G₁.left ⟶ A₁.left := Jg₁.hom.left ≫ pullback.fst A₁.hom b₁
    let q₂ : G₂.left ⟶ A₂.left := Jg₂.hom.left ≫ pullback.fst A₂.hom b₂
    let e₁ := rationalConfigurationGeometricFieldAlgEquiv k κ s
    let e₂ := rationalConfigurationGeometricFieldAlgEquiv k κ t
    let p₁ := rationalConfigurationBoundaryPlace k κ s
    let p₂ := fun d : s => rationalConfigurationBoundaryPlace k κ t (τ d)
    let W₁ := fun d : s => (M.reparametrizeFieldBoundaryEquiv e₁ j₁ (p₁ d)).val
    let W₂ := fun d : s => (M.reparametrizeFieldBoundaryEquiv e₂ j₂ (p₂ d)).val
    let : IsCurveOver κ Y₁.functionField := rationalConfigurationFunctionField_isCurveOver k κ s
    let : IsCurveOver κ Y₂.functionField := rationalConfigurationFunctionField_isCurveOver k κ t
    let : CharZero Y₁.functionField := Algebra.charZero_of_charZero (R := κ) (A := Y₁.functionField)
    let : CharZero Y₂.functionField := Algebra.charZero_of_charZero (R := κ) (A := Y₂.functionField)
    let : IsSepClosure Y₁.functionField Ω := inferInstance
    let : IsSepClosure Y₂.functionField Ω := inferInstance
    let y₁ := Y₁.genericExtensionMorphism Ω
    let y₂ := Y₂.genericExtensionMorphism Ω
    let mG₁ := (proPMetabelianMk p (rationalConfigurationGeometricGroup k κ s Ω)).toMonoidHom
    let mG₂ := (proPMetabelianMk p (rationalConfigurationGeometricGroup k κ t Ω)).toMonoidHom
    let eG := (rationalConfigurationMarkedGeometricEquiv k κ s t Ω Ω p Φ hΦ).toMulEquiv
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    let power := finitePadicUnitPowerEquiv p r R
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity κ (n : ℕ)) u
    ∀ (hq₁ : DenseRange q₁) (hq₂ : DenseRange q₂)
      (z₁ : (fiber (X₁.genericExtensionMorphism Ω)).obj A₁)
      (z₂ : (fiber (X₂.genericExtensionMorphism Ω)).obj A₂)
      (v₁ : (fiber y₁).obj G₁) (v₂ : (fiber y₂).obj G₂)
      (C₁ : RatFunc κ ≃ₐ[κ] G₁.left.functionField) (C₂ : RatFunc κ ≃ₐ[κ] G₂.left.functionField),
    let : Algebra (originalFieldGeometricScheme k κ S).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ S Ω
    let : Algebra (originalFieldGeometricScheme k κ T).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ T Ω
    ∀ (hz₁ : x₁ ≫ J₁.hom = rationalConfigurationArithmeticBasePoint k κ S Ω)
      (hz₂ : x₂ ≫ J₂.hom = rationalConfigurationArithmeticBasePoint k κ T Ω)
      (_hzA₁ : actualFiberPointLift (X₁.genericExtensionMorphism Ω) A₁ z₁ = x₁)
      (_hzA₂ : actualFiberPointLift (X₂.genericExtensionMorphism Ω) A₂ z₂ = x₂)
      (_hCoeff₁ : C₁.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) =
        (q₁.functionFieldMap hq₁).comp C₀₁.toRingHom)
      (_hCoeff₂ : C₂.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) =
        (q₂.functionFieldMap hq₂).comp C₀₂.toRingHom)
      (_hGPower₁ : NativeCyclicPowerChart n e₁ C₁)
      (_hGPower₂ : NativeCyclicPowerChart n e₂ C₂)
      (_hGΩ₁ : NativeCyclicAmbientChart κ Ω G₁ v₁ C₁.toRingEquiv)
      (_hGΩ₂ : NativeCyclicAmbientChart κ Ω G₂ v₂ C₂.toRingEquiv)
      (labels : FixedNativeCyclicLabels k k s t τ a b c p r u S T E₁ E₂)
      (N : ∀ d : s, CyclicNativeFiberMatching (p ^ r) ((u : ℤ_[p]).toZModPow r).val
        (C₁ RatFunc.X) (C₂ RatFunc.X) (W₁ d) (W₂ d))
      (_hNative : ∀ d : s,
        let V₁ := W₁ d
        let V₂ := W₂ d
        let : Algebra V₁.toValuationSubring Ω := placeBaseAmbientAlgebra V₁
        let : Algebra V₂.toValuationSubring Ω := placeBaseAmbientAlgebra V₂
        let : IsScalarTower V₁.toValuationSubring Y₁.functionField Ω := placeBaseAmbientTower V₁
        let : IsScalarTower V₂.toValuationSubring Y₂.functionField Ω := placeBaseAmbientTower V₂
        ∃ (Q₁ : Ideal (integralClosure V₁.toValuationSubring Ω))
          (Q₂ : Ideal (integralClosure V₂.toValuationSubring Ω)), Q₁.IsMaximal ∧ Q₂.IsMaximal ∧
          (Q₁.inertia Gal(Ω/Y₁.functionField)).map (absoluteGenericGaloisToFundamentalGroup Y₁ Ω) =
            rationalConfigurationChosenInertia k κ s Ω (p₁ d) ∧
          (Q₂.inertia Gal(Ω/Y₂.functionField)).map (absoluteGenericGaloisToFundamentalGroup Y₂ Ω) =
            rationalConfigurationChosenInertia k κ t Ω (p₂ d) ∧
          ∃ g : MaxSolvQuot (rationalConfigurationProPGroup k κ t Ω p) 2,
            ((rationalConfigurationMetabelianInertia k κ s Ω p (p₁ d)).map eG.toMonoidHom).map
              (MulAut.conj g).toMonoidHom =
                rationalConfigurationMetabelianInertia k κ t Ω p (p₂ d) ∧
            MarkedPointedCoverPlaceFiberWithFixedMatching Ω Ω G₁ G₂ R v₁ v₂ mG₁ mG₂
              (rationalConfigurationNamedKummerCharacter k κ s Ω n w₁)
              (rationalConfigurationNamedKummerCharacter k κ t Ω n w₂) eG power V₁ V₂
              Q₁ Q₂ g (N d).placeMatching)
      (_hFinite : ∀ (i : I) (z : E₁), z.val ^ (p ^ r) = r₁ i →
        ∀ w : Place.galoisPlaceFiber (L := G₁.left.functionField) (W₁ i.val),
          w.val = Place.congrEquiv C₁.toRingEquiv C₁.commutes
            (placeOfPoint κ (algebraMap k κ z.val)) →
          ((N i.val).placeMatching w).val = Place.congrEquiv C₂.toRingEquiv C₂.commutes
            (placeOfPoint κ (algebraMap k κ (labels.matching z).val)))
      (_hInfinite : ∀ w : Place.galoisPlaceFiber (L := G₁.left.functionField) (W₁ b),
        w.val = Place.congrEquiv C₁.toRingEquiv C₁.commutes (placeInfty κ) ∧
        ((N b).placeMatching w).val = Place.congrEquiv C₂.toRingEquiv C₂.commutes (placeInfty κ)),
      let : IsAlgClosure (originalFieldGeometricScheme k κ S).functionField Ω :=
        rationalConfigurationSharedAmbient_isAlgClosure k κ S Ω
      let : IsAlgClosure (originalFieldGeometricScheme k κ T).functionField Ω :=
        rationalConfigurationSharedAmbient_isAlgClosure k κ T Ω
      let π₁ := rationalConfigurationArithmeticProjection k κ s Ω
      let π₂ := rationalConfigurationArithmeticProjection k κ t Ω
      let η₁ := rationalConfigurationArithmeticBasePoint k κ s Ω
      let η₂ := rationalConfigurationArithmeticBasePoint k κ t Ω
      let ηS := rationalConfigurationArithmeticBasePoint k κ S Ω
      let ηT := rationalConfigurationArithmeticBasePoint k κ T Ω
      let iA₁ := (pointedFundamentalGroupHom A₁.hom x₁ η₁ hx₁).toMonoidHom
      let iA₂ := (pointedFundamentalGroupHom A₂.hom x₂ η₂ hx₂).toMonoidHom
      let fRaw := (pointedFundamentalGroupHom J₁.hom x₁ ηS hz₁).toMonoidHom
      let gRaw := (pointedFundamentalGroupHom J₂.hom x₂ ηT hz₂).toMonoidHom
      let τY := labels.projective.matching
      let εS := rationalConfigurationBoundaryPlaceEquiv k κ S
      let εT := rationalConfigurationBoundaryPlaceEquiv k κ T
      let τB := εS.symm.trans (τY.trans εT)
      let decomp := NativeCyclicRawDecomposition k κ S T τY Ω Ω p π₁ π₂ Φ iA₁ iA₂ fRaw gRaw
      let inertia := NativeCyclicRawInertia k κ S T τB Ω Ω p π₁ π₂ Φ iA₁ iA₂ fRaw gRaw e (u : ℤ_[p])
      result decomp inertia u

end AnabelianGeometry.KummerTheory
