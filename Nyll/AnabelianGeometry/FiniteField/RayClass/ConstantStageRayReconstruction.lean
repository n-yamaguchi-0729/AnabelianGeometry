/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayBaseChange
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayConstruction
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageComparison
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRaySource
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageBoundary
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GenericMarkedRayReconstruction
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStagePointCoordinates
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageMarkedPointNaturality
public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedBasePointReconstruction
public import Nyll.AnabelianGeometry.FiniteField.RayClass.FirstRayReconstruction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FiniteConstantRayReindex
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConstantBaseChangeCompactification
public import Mathlib.Basic.Finite.Defs
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceClosure

/-!
# Local Artin closures and abelianization on the actual constant stages

The reconstructed ray map preserves the local Artin closure at each
corresponding place. Its comparison with the arithmetic subgroup map
gives the square used in relative transfer covariance.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve TopologicalSpace
open FunctionField FunctionField.RayClass LocalClassFieldTheory
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- Transport local Artin closures through representative-preserving boundary
comparisons and compatible finite-constant ray and place maps. -/
private theorem rayLocalClosure_of_finiteConstantComparison
    (k E F₁ F₂ : Type) [Field k] [Finite k] [Field E] [Finite E]
    [Field F₁] [Field F₂] [Algebra k E] [Algebra.IsIntegral k E]
    [Algebra k F₁] [Algebra E F₁] [IsScalarTower k E F₁]
    [Algebra k F₂] [Algebra E F₂] [IsScalarTower k E F₂]
    [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁] [FunctionField k F₁]
    [Algebra (RatFunc E) F₁] [IsScalarTower E (RatFunc E) F₁] [FunctionField E F₁]
    [HasPrincipalDivisors k F₁] [HasPrincipalDivisors E F₁]
    [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂] [FunctionField k F₂]
    [Algebra (RatFunc E) F₂] [IsScalarTower E (RatFunc E) F₂] [FunctionField E F₂]
    [HasPrincipalDivisors k F₂] [HasPrincipalDivisors E F₂]
    (M₁ : FunctionField.RayClass.Modulus k F₁)
    (M₂ : FunctionField.RayClass.Modulus k F₂)
    (m₁ : FunctionField.RayClass.Modulus E F₁)
    (m₂ : FunctionField.RayClass.Modulus E F₂)
    (b₁ : (localAbsoluteAbelianProfinite F₁ ⧸ artinRaySubgroup M₁) ≃*
      (localAbsoluteAbelianProfinite F₁ ⧸ artinRaySubgroup m₁))
    (b₂ : (localAbsoluteAbelianProfinite F₂ ⧸ artinRaySubgroup M₂) ≃*
      (localAbsoluteAbelianProfinite F₂ ⧸ artinRaySubgroup m₂))
    (hb₁ : ∀ a : localAbsoluteAbelianProfinite F₁,
      b₁ (QuotientGroup.mk' (artinRaySubgroup M₁) a) =
        QuotientGroup.mk' (artinRaySubgroup m₁) a)
    (hb₂ : ∀ a : localAbsoluteAbelianProfinite F₂,
      b₂ (QuotientGroup.mk' (artinRaySubgroup M₂) a) =
        QuotientGroup.mk' (artinRaySubgroup m₂) a)
    (rayMap : (localAbsoluteAbelianProfinite F₁ ⧸ artinRaySubgroup M₁) →
      (localAbsoluteAbelianProfinite F₂ ⧸ artinRaySubgroup M₂))
    (finiteRayMap : (localAbsoluteAbelianProfinite F₁ ⧸ artinRaySubgroup m₁) →
      (localAbsoluteAbelianProfinite F₂ ⧸ artinRaySubgroup m₂))
    (placeMap : Place k F₁ → Place k F₂)
    (finitePlaceMap : Place E F₁ → Place E F₂)
    (hray : ∀ g : localAbsoluteAbelianProfinite F₁ ⧸ artinRaySubgroup M₁,
      b₂ (rayMap g) = finiteRayMap (b₁ g))
    (hplace : ∀ w : Place k F₁,
      placeMap w = (finitePlaceMap (w.extendConstants E)).forgetConstants (K := k))
    (hfinite : ∀ (w : Place E F₁)
      (g : localAbsoluteAbelianProfinite F₁ ⧸ artinRaySubgroup m₁),
      g ∈ (localRayAbsoluteArtin m₁ w).range.topologicalClosure ↔
        finiteRayMap g ∈
          (localRayAbsoluteArtin m₂ (finitePlaceMap w)).range.topologicalClosure)
    (w : Place k F₁)
    (g : localAbsoluteAbelianProfinite F₁ ⧸ artinRaySubgroup M₁) :
    g ∈ (localRayAbsoluteArtin M₁ w).range.topologicalClosure ↔
      rayMap g ∈ (localRayAbsoluteArtin M₂ (placeMap w)).range.topologicalClosure := by
  have leftBoundary := rayLocalClosure_forgetConstants_of_mk
    k E F₁ m₁ (w.extendConstants E) M₁ b₁ hb₁ g
  have rightBoundary := rayLocalClosure_forgetConstants_of_mk
    k E F₂ m₂ (finitePlaceMap (w.extendConstants E)) M₂ b₂ hb₂ (rayMap g)
  have sourcePlaceComparison : (w.extendConstants E).forgetConstants (K := k) = w :=
    (Place.constantFieldEquiv k E).symm_apply_apply w
  rw [sourcePlaceComparison] at leftBoundary
  rw [← hplace w, hray g] at rightBoundary
  exact leftBoundary.trans ((hfinite (w.extendConstants E) (b₁ g)).trans rightBoundary.symm)

attribute [local instance] GeometricallyIrreducible.geometricallyConnected
  constantCover_isConnected finite_finiteConstantsInClosure constantField_specMap_isFiniteEtale
  constantStageConstants_isSepClosure
  EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale
  EtaleFundamentalGroups.isNormalIntegral_left_of_isConnected_finiteEtale
  EtaleFundamentalGroups.isLocallyNoetherian_left_finiteEtale

variable (k κ Ω₁ Ω₂ : Type) [Field k] [Fintype k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]

attribute [local instance]
  constantStageRayReconstruction_firstOpenGeometricallyIntegral
  constantStageRayReconstruction_secondOpenGeometricallyIntegral

variable [Algebra (RatFunc k) U₁.functionField]
  [let : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₁.functionField] [FunctionField k U₁.functionField]
  [Algebra (RatFunc k) U₂.functionField]
  [let : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₂.functionField] [FunctionField k U₂.functionField]
  (n : ℕ) [NeZero n]

local notation "E" =>
  (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n))
local notation "L₁" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k U₁.functionField Ω₁
    n))
local notation "L₂" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k U₂.functionField Ω₂
    n))
local notation "W₁" =>
  (CategoryTheory.Functor.obj (pullback (j₁ ≫ c₁))) (originalConstantFieldCover k E)
local notation "W₂" =>
  (CategoryTheory.Functor.obj (pullback (j₂ ≫ c₂))) (originalConstantFieldCover k E)
local notation "cE₁" => constantBaseChangeCompactificationStructure k E c₁
local notation "cE₂" => constantBaseChangeCompactificationStructure k E c₂
local notation "jE₁" => constantBaseChangeOpen k E c₁ j₁
local notation "jE₂" => constantBaseChangeOpen k E c₂ j₂
local notation "p₁" => constantDegreeStageGenericSource k κ Ω₁ (j₁ ≫ c₁) n
local notation "p₂" => constantDegreeStageGenericSource k κ Ω₂ (j₂ ≫ c₂) n
local notation "s₁" => ξ L₁ (SeparableClosure L₁) ≫ p₁
local notation "s₂" => ξ L₂ (SeparableClosure L₂) ≫ p₂

attribute [local instance]
  constantStageRayReconstruction_constantsFiniteDimensional
  constantStageRayReconstruction_constantsFintype
  constantStageRayReconstruction_firstStageSmooth
  constantStageRayReconstruction_secondStageSmooth
  constantStageRayReconstruction_firstStageGeometricallyIntegral
  constantStageRayReconstruction_secondStageGeometricallyIntegral
  constantStageRayReconstruction_firstStageOpenConnected
  constantStageRayReconstruction_secondStageOpenConnected
  constantStageRayReconstruction_firstStageAffine
  constantStageRayReconstruction_secondStageAffine

local notation "hp₁" => constantStageGenericSource_base k κ Ω₁ c₁ j₁ n
local notation "hp₂" => constantStageGenericSource_base k κ Ω₂ c₂ j₂ n
local notation "mE₁" => genericSourceBoundaryModulus cE₁ jE₁ p₁ hp₁
local notation "mE₂" => genericSourceBoundaryModulus cE₂ jE₂ p₂ hp₂
local notation "m₁" => reindexAlongPlaces L₁
  (openSourceBoundaryModulus c₁ j₁ : FunctionField.RayClass.Modulus k U₁.functionField)
local notation "m₂" => reindexAlongPlaces L₂
  (openSourceBoundaryModulus c₂ j₂ : FunctionField.RayClass.Modulus k U₂.functionField)
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)

local notation "rE₁" =>
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₁ ≫ c₁) :
    CategoryTheory.Comma.left (CategoryTheory.MorphismProperty.Comma.toComma W₁) ⟶
      Spec (CommRingCat.of E))
local notation "rE₂" =>
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₂ ≫ c₂) :
    CategoryTheory.Comma.left (CategoryTheory.MorphismProperty.Comma.toComma W₂) ⟶
      Spec (CommRingCat.of E))
local notation "hrE₁" => (constantBaseChangeOpen_structure k E c₁ j₁ : jE₁ ≫ cE₁ = rE₁)
local notation "hrE₂" => (constantBaseChangeOpen_structure k E c₂ j₂ : jE₂ ≫ cE₂ = rE₂)

variable (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)

attribute [local instance]
  constantStageRayReconstruction_constantsCharP

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)).toMonoidHom.ker)
  (he : ∀ z, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)) (e z) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)) z)
  (hhyperbolic₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

local notation "eN" => constantStageMarkedEquiv k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) n sigma e he
local notation "heN" => constantStageMarkedEquiv_over_base
  k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) n sigma e he
local notation "hhyperE₁" => (Iff.mpr (constantCover_hyperbolic_iff k E κ c₁ j₁)) hhyperbolic₁
local notation "hhyperE₂" => (Iff.mpr (constantCover_hyperbolic_iff k E κ c₂ j₂)) hhyperbolic₂

local notation "vE" => constantStageFiniteConstantPlaceEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

local notation "v" => constantStageRayPlaceEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The stage place map extends the source constants and forgets the target constants. -/
private theorem constantStageRayPlaceEquiv_forgetConstants :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    ∀ (w : Place k L₁),
    v w = (vE (w.extendConstants E)).forgetConstants (K := k) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion w
  change (Place.constantFieldEquiv k E : Place k L₂ ≃ Place E L₂).symm
    (vE ((Place.constantFieldEquiv k E : Place k L₁ ≃ Place E L₁) w)) = _
  exact Place.constantFieldEquiv_symm_apply (K := k) (K' := E) (vE (w.extendConstants E))

local notation "γE" => constantStageFiniteConstantRayEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The native ray map carries the local Artin closure at the corresponding
finite-constant place. -/
private theorem constantStageFiniteConstantRayEquiv_localClosure :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    ∀ [Algebra (RatFunc E) L₁] [IsScalarTower E (RatFunc E) L₁] [FunctionField E L₁]
      [HasPrincipalDivisors E L₁]
      [Algebra (RatFunc E) L₂] [IsScalarTower E (RatFunc E) L₂] [FunctionField E L₂]
      [HasPrincipalDivisors E L₂],
    ∀ (w : Place E L₁) (g : localAbsoluteAbelianProfinite L₁ ⧸ artinRaySubgroup mE₁),
    g ∈ (localRayAbsoluteArtin mE₁ w).range.topologicalClosure ↔
      γE g ∈ (localRayAbsoluteArtin mE₂ (vE w)).range.topologicalClosure := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
  let stageMarked := eN
  let stageMarking := heN
  intro firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion _ _ _ _
    _ _ _ _ w g
  have h := genericMarkedRayEquivOfSigma_localClosure_of_structure_eq
    E κ cE₁ cE₂ jE₁ jE₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq
    rE₁ rE₂ hrE₁ hrE₂ stageMarked stageMarking hhyperE₁ hhyperE₂ w g
  exact h

local notation "boundaryRay₁" => constantStageBoundaryRayEquiv k κ Ω₁ c₁ j₁ n
local notation "boundaryRay₂" => constantStageBoundaryRayEquiv k κ Ω₂ c₂ j₂ n

local notation "γ" => constantStageRayEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The same stage ray map carries exactly the original closed local
Artin images at the actual corresponding places. -/
theorem constantStageRayEquiv_localClosure :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _baseStageTower₁ : IsScalarTower k U₁.functionField L₁ :=
      IntermediateField.isScalarTower L₁
    let _baseStageTower₂ : IsScalarTower k U₂.functionField L₂ :=
      IntermediateField.isScalarTower L₂
    let _stageFiniteDimensional₁ : FiniteDimensional U₁.functionField L₁ :=
      (fullConstantDegreeStage k U₁.functionField Ω₁ n).finiteDimensional
    let _stageFiniteDimensional₂ : FiniteDimensional U₂.functionField L₂ :=
      (fullConstantDegreeStage k U₂.functionField Ω₂ n).finiteDimensional
    let sourceModulus₁ : FunctionField.RayClass.Modulus k U₁.functionField :=
      openSourceBoundaryModulus c₁ j₁
    let sourceModulus₂ : FunctionField.RayClass.Modulus k U₂.functionField :=
      openSourceBoundaryModulus c₂ j₂
    let stageModulus₁ : FunctionField.RayClass.Modulus k L₁ :=
      reindexAlongPlaces L₁ sourceModulus₁
    let stageModulus₂ : FunctionField.RayClass.Modulus k L₂ :=
      reindexAlongPlaces L₂ sourceModulus₂
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    ∀ [Algebra (RatFunc k) L₁] [IsScalarTower k (RatFunc k) L₁] [FunctionField k L₁]
      [Algebra (RatFunc E) L₁] [IsScalarTower E (RatFunc E) L₁] [FunctionField E L₁]
      [HasPrincipalDivisors k L₁] [HasPrincipalDivisors E L₁]
      [Algebra (RatFunc k) L₂] [IsScalarTower k (RatFunc k) L₂] [FunctionField k L₂]
      [Algebra (RatFunc E) L₂] [IsScalarTower E (RatFunc E) L₂] [FunctionField E L₂]
      [HasPrincipalDivisors k L₂] [HasPrincipalDivisors E L₂],
    ConstantStageRayData.LocalClosureOfFields stageModulus₁ stageModulus₂ γ v := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower baseStageTower₁ baseStageTower₂
    stageFiniteDimensional₁ stageFiniteDimensional₂
    sourceModulus₁ sourceModulus₂ stageModulus₁ stageModulus₂
    firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _
  unfold ConstantStageRayData.LocalClosureOfFields
  intro w g
  have firstRepresentative := constantStageBoundaryRayEquiv_mk k κ Ω₁ c₁ j₁ n
  have secondRepresentative := constantStageBoundaryRayEquiv_mk k κ Ω₂ c₂ j₂ n
  have rayComparison := constantStageRayEquiv_comparison k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
    sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
  have placeComparison := constantStageRayPlaceEquiv_forgetConstants
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
  have finiteClosure := constantStageFiniteConstantRayEquiv_localClosure
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
  have result := rayLocalClosure_of_finiteConstantComparison
    k E L₁ L₂ stageModulus₁ stageModulus₂ mE₁ mE₂ boundaryRay₁ boundaryRay₂
    firstRepresentative secondRepresentative γ (γE) v vE
    rayComparison placeComparison (by with_reducible exact finiteClosure) w g
  with_reducible exact result

local notation "G" => constantDegreeOpenNormal k κ n
local notation "H₁" => constantStageSourcePreimageEquiv k κ Ω₁ (j₁ ≫ c₁) n
local notation "H₂" => constantStageSourcePreimageEquiv k κ Ω₂ (j₂ ≫ c₂) n
local notation "e₁" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "he₁" => firstEquivOfMarked_over_base sigma π₁ π₂ e he
local notation "αH" => arithmeticPreimageCoverAbelianEquivOfFirst π₁ π₂ e₁ he₁ G

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The actual native stage ray map is induced by the original
arithmetic-subgroup map of the same original first quotient. -/
theorem constantStageRayEquiv_abelian :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _baseStageTower₁ : IsScalarTower k U₁.functionField L₁ :=
      IntermediateField.isScalarTower L₁
    let _baseStageTower₂ : IsScalarTower k U₂.functionField L₂ :=
      IntermediateField.isScalarTower L₂
    let _stageFiniteDimensional₁ : FiniteDimensional U₁.functionField L₁ :=
      (fullConstantDegreeStage k U₁.functionField Ω₁ n).finiteDimensional
    let _stageFiniteDimensional₂ : FiniteDimensional U₂.functionField L₂ :=
      (fullConstantDegreeStage k U₂.functionField Ω₂ n).finiteDimensional
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    ∀ [Algebra (RatFunc k) L₁] [IsScalarTower k (RatFunc k) L₁] [FunctionField k L₁]
      [Algebra (RatFunc E) L₁] [IsScalarTower E (RatFunc E) L₁] [FunctionField E L₁]
      [HasPrincipalDivisors k L₁] [HasPrincipalDivisors E L₁]
      [Algebra (RatFunc k) L₂] [IsScalarTower k (RatFunc k) L₂] [FunctionField k L₂]
      [Algebra (RatFunc E) L₂] [IsScalarTower E (RatFunc E) L₂] [FunctionField E L₂]
      [HasPrincipalDivisors k L₂] [HasPrincipalDivisors E L₂],
    ∀ (a : TopologicalAbelianization (arithmeticPreimageCover π₁ G).toSubgroup),
    γ (constantStageRayPreimageHom k κ Ω₁ c₁ j₁ n a) =
      constantStageRayPreimageHom k κ Ω₂ c₂ j₂ n (αH a) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
  let nativeAbelian := constantStageRayNativeAbelianEquiv
    (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
    (j₁ := j₁) (j₂ := j₂) (n := n) (sigma := sigma) (e := e) (he := he)
  intro firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower baseStageTower₁ baseStageTower₂
    stageFiniteDimensional₁ stageFiniteDimensional₂
    firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ a
  obtain ⟨z, rfl⟩ := (TopologicalAbelianization.congr H₁).surjective a
  have sourceValue := constantStageRayPreimageHom_source k κ Ω₁ c₁ j₁ n z
  have nativeSquare :
      TopologicalAbelianization.congr H₂ (nativeAbelian z) =
        αH (TopologicalAbelianization.congr H₁ z) :=
    constantStageMarkedEquiv_abelian k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) n sigma e he z
  have targetValue := constantStageRayPreimageHom_source k κ Ω₂ c₂ j₂ n (nativeAbelian z)
  have finiteSquare := constantStageFiniteConstantRayEquiv_abelian k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
    sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ z
  have comparison := constantStageRayEquiv_comparison k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
    sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
    (constantStageRayPreimageHom k κ Ω₁ c₁ j₁ n (TopologicalAbelianization.congr H₁ z))
  have sourceBoundary :=
    (congrArg (boundaryRay₁) sourceValue).trans ((boundaryRay₁).apply_symm_apply _)
  have targetCoordinate := congrArg (constantStageRayPreimageHom k κ Ω₂ c₂ j₂ n) nativeSquare
  have targetBoundary :=
    (congrArg (boundaryRay₂) (targetCoordinate.symm.trans targetValue)).trans
      ((boundaryRay₂).apply_symm_apply _)
  have sourceTransport := congrArg (γE) sourceBoundary
  have square := comparison.trans (sourceTransport.trans (finiteSquare.trans targetBoundary.symm))
  exact (boundaryRay₂).injective square

end AnabelianGeometry.FiniteField.ArithmeticSection
