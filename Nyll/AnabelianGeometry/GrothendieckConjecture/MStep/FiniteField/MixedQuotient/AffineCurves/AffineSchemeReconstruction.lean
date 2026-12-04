/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionGalois

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayBaseChange
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageFieldPresentation
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageGaloisCoordinates
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayFamilies
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayConjugation
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageReconstructedFunction
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayPlaceTower
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.AnabelianGeometry.FunctionField.CofinalConstantStageAdditivity
public import Nyll.AnabelianGeometry.FunctionField.CurveModelsFromMultiplicativeMap
public import Nyll.EtaleFundamentalGroups.Inertia.GenericSourceCurveModelPlaces
public import Nyll.SchemeTheory.FunctionFields.GaloisEquivariantDescent
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Abelian.ArithmeticMetabelianMixedQuotient
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.Category.Ring.Basic

/-!
# Field and scheme reconstruction from a finite-field marked mixed isomorphism

Let `U₁` and `U₂` be affine hyperbolic curves over the finite field `k`,
with smooth proper geometrically integral compactifications `X₁` and `X₂`.
The input `e` identifies their marked mixed arithmetic quotients and `he`
preserves the arithmetic projection. A prime in `sigma` is required to
differ from the characteristic, and the geometric boundary has at least
three points. The boundary points need not be rational over `k`.

`exists_markedFieldEquiv_with_constantStages` constructs an isomorphism of
the original function fields and a compatible isomorphism of their
geometric constant extensions. On a cofinal tail of finite constant
stages, it retains the reconstructed ray functions and their compatibility
with both field inclusions. The original place orders are preserved.

`exists_markedSchemeIso_with_constantStages` realizes the same field map
by isomorphisms of the compactifications and affine opens. It retains the
closed-point correspondence and the square at the original generic
sources. The map is semilinear: its automorphism of `k` is part of the
output. The result asserts existence of these scheme isomorphisms.

The construction follows the finite-field GCFT route of
[Yamaguchi (2024), §2](https://arxiv.org/abs/2302.09253). Additivity uses
[Tamagawa (1997), Lemma 4.7](https://doi.org/10.1023/A:1000114400142).
The source presentations, principal divisors, stage compatibility,
and Galois descent maps are supplied by the preceding constructions.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve TopologicalSpace
open FunctionField FunctionField.RayClass LocalClassFieldTheory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open ArithmeticSection ConstantStageRayData

attribute [local instance] Data.field Data.baseAlgebra
  Constants.field Constants.finite Constants.baseAlgebra Constants.finiteDimensional
  Constants.stageAlgebra Constants.tower

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

attribute [local instance]
  stageRatFuncAlgebra stageRatFuncTower stageFunctionField stagePrincipalDivisors
  FunctionField.constantAlgebra FunctionField.constantScalarTower

attribute [local instance] GeometricallyIrreducible.geometricallyConnected
  GeometricallyIntegral.comp_of_isOpenImmersion

local instance finiteFieldSchemeReconstruction_smoothOpenCurve
    {k : Type} [Field k] {X U : Scheme}
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j] : SmoothOfRelativeDimension 1 (j ≫ c) :=
  inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j ≫ c))

local instance finiteFieldSchemeReconstruction_integralOpenDominant
    {X U : Scheme} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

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

local notation "K₁" => U₁.functionField
local notation "K₂" => U₂.functionField
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)

local notation "I" => FunctionField.RayClass.GeometricArtinIndex k K₁ Ω₁
local notation "θ" => geometricArtinIndexOrderIso k K₁ Ω₁ k K₂ Ω₂
local notation "L₁" => geometricArtinStageField k K₁ Ω₁
local notation "L₂" => fun i : I => geometricArtinStageField k K₂ Ω₂ (θ i)
local notation "E" =>
  fun i : I => (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ
    (FunctionField.RayClass.GeometricArtinIndex.degree i)))
local notation "G₁" => geometricConstantExtension k K₁ Ω₁
local notation "G₂" => geometricConstantExtension k K₂ Ω₂
local notation "m₁" => openSourceBoundaryModulus c₁ j₁
local notation "m₂" => openSourceBoundaryModulus c₂ j₂
local notation "M₁" => fun i : I => reindexAlongPlaces (L₁ i) m₁
local notation "M₂" => fun i : I => reindexAlongPlaces (L₂ i) m₂

local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)

variable (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)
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
  (hhyperbolic₁ : 0 < 2 * (geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))
  (hthree : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁))

local notation "γ" => fun i : I => constantStageRayEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
  (FunctionField.RayClass.GeometricArtinIndex.degree i) sigma p hpSigma q hpq e he hhyperbolic₁
      hhyperbolic₂
local notation "v" => fun i : I => constantStageRayPlaceEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
  (FunctionField.RayClass.GeometricArtinIndex.degree i) sigma p hpSigma q hpq e he hhyperbolic₁
      hhyperbolic₂
local notation "hclosure" => fun i : I => constantStageRayEquiv_localClosure
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ (FunctionField.RayClass.GeometricArtinIndex.degree i) sigma p hpSigma q hpq
      e he hhyperbolic₁ hhyperbolic₂
local notation "hdegree" => fun i : I => constantStageRayEquiv_degree
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ (FunctionField.RayClass.GeometricArtinIndex.degree i) sigma p hpSigma q hpq
      e he hhyperbolic₁ hhyperbolic₂
local notation "hplaces" => fun (i l : I) (hil : i ≤ l) (w : Place k (L₁ l)) =>
  (Eq.symm (constantStageRayPlaceEquiv_restrict_tower
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
      i l hil w))
local notation "hmodulus" => fun i : I => constantStageRayPlaceEquiv_modulus
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ (FunctionField.RayClass.GeometricArtinIndex.degree i) sigma p hpSigma q hpq
      e he hhyperbolic₁ hhyperbolic₂
local notation "hartin" => constantStageReconstructedRestrictedRayEquiv_transfer_artin
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "eX" => closedBaseEquivOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "v₀" => originalFirstPlaceEquiv c₁ j₁ c₂ j₂ eX
local notation "inc₁" => fun i : I => fullConstantStageGeometricInclusion k K₁ Ω₁
    (FunctionField.RayClass.GeometricArtinIndex.degree i)
local notation "inc₂" => fun i : I => fullConstantStageGeometricInclusion k K₂ Ω₂
  (FunctionField.RayClass.GeometricArtinIndex.degree (θ i))

/-- The original field and its retained cofinal-stage reconstruction data. -/
def markedFieldReconstructionWithConstantStagesStatement : Prop :=
    let _ : IsLocallyNoetherian X₁ :=
      LocallyOfFiniteType.isLocallyNoetherian c₁
    let _ : IsLocallyNoetherian X₂ :=
      LocallyOfFiniteType.isLocallyNoetherian c₂
    let _ : IsLocallyNoetherian U₁ :=
      isLocallyNoetherian_of_isOpenImmersion j₁
    let _ : IsLocallyNoetherian U₂ :=
      isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField :=
      (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k U₂.functionField :=
      (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let firstSourcePresentation :=
      CurveModel.genericFieldSourceRatFuncAlgebra (j₁ ≫ c₁) p₁
        (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
    let secondSourcePresentation :=
      CurveModel.genericFieldSourceRatFuncAlgebra (j₂ ≫ c₂) p₂
        (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂))
    let firstRatFuncAlgebra : Algebra (RatFunc k) K₁ :=
      firstSourcePresentation.val
    let secondRatFuncAlgebra : Algebra (RatFunc k) K₂ :=
      secondSourcePresentation.val
    let firstRatFuncTower : IsScalarTower k (RatFunc k) K₁ :=
      firstSourcePresentation.property.1
    let secondRatFuncTower : IsScalarTower k (RatFunc k) K₂ :=
      secondSourcePresentation.property.1
    let firstFunctionField : FunctionField k K₁ :=
      firstSourcePresentation.property.2.1
    let secondFunctionField : FunctionField k K₂ :=
      secondSourcePresentation.property.2.1
    let nativeStages₁ : I → Data k :=
      fun i => native k Ω₁ c₁ j₁ i.degree
    let nativeStages₂ : GeometricArtinIndex k K₂ Ω₂ → Data k :=
      fun i => native k Ω₂ c₂ j₂ i.degree
    let constantStages₁ : ∀ i : I, Constants (nativeStages₁ i) :=
      fun i => constants k κ Ω₁ c₁ j₁ i.degree
    let constantStages₂ : ∀ i : I, Constants (nativeStages₂ (θ i)) :=
      fun i => constants k κ Ω₂ c₂ j₂ i.degree
    let nativeBaseTowers₁ : ∀ t : I,
        IsScalarTower k K₁ (geometricArtinStageField k K₁ Ω₁ t) :=
      fun t => IntermediateField.isScalarTower (geometricArtinStageField k K₁ Ω₁
          t).toIntermediateField
    let nativeFiniteDimensionals₁ : ∀ t : I,
        FiniteDimensional K₁ (geometricArtinStageField k K₁ Ω₁ t) :=
      fun t => (geometricArtinStageField k K₁ Ω₁ t).finiteDimensional
    let _ : ∀ t : I,
        Algebra (RatFunc k) (geometricArtinStageField k K₁ Ω₁ t) :=
      fun t => (nativeStages₁ t).presentation.ratFuncAlgebra
    let _ : ∀ t : I,
        IsScalarTower k (RatFunc k) (geometricArtinStageField k K₁ Ω₁ t) :=
      fun t => (nativeStages₁ t).presentation.ratFuncTower
    let _ : ∀ t : I,
        FunctionField k (geometricArtinStageField k K₁ Ω₁ t) :=
      fun t => (nativeStages₁ t).presentation.functionField
    let _ : ∀ t : I,
        HasPrincipalDivisors k (geometricArtinStageField k K₁ Ω₁ t) :=
      fun t => (nativeStages₁ t).presentation.principalDivisors
    let nativeBaseTowers₂ : ∀ t : FunctionField.RayClass.GeometricArtinIndex k K₂ Ω₂,
        IsScalarTower k K₂ (geometricArtinStageField k K₂ Ω₂ t) :=
      fun t => IntermediateField.isScalarTower (geometricArtinStageField k K₂ Ω₂
          t).toIntermediateField
    let nativeFiniteDimensionals₂ : ∀ t : FunctionField.RayClass.GeometricArtinIndex k K₂ Ω₂,
        FiniteDimensional K₂ (geometricArtinStageField k K₂ Ω₂ t) :=
      fun t => (geometricArtinStageField k K₂ Ω₂ t).finiteDimensional
    let _ : ∀ t : FunctionField.RayClass.GeometricArtinIndex k K₂ Ω₂,
        Algebra (RatFunc k) (geometricArtinStageField k K₂ Ω₂ t) :=
      fun t => (nativeStages₂ t).presentation.ratFuncAlgebra
    let _ : ∀ t : FunctionField.RayClass.GeometricArtinIndex k K₂ Ω₂,
        IsScalarTower k (RatFunc k) (geometricArtinStageField k K₂ Ω₂ t) :=
      fun t => (nativeStages₂ t).presentation.ratFuncTower
    let _ : ∀ t : FunctionField.RayClass.GeometricArtinIndex k K₂ Ω₂,
        FunctionField k (geometricArtinStageField k K₂ Ω₂ t) :=
      fun t => (nativeStages₂ t).presentation.functionField
    let _ : ∀ t : FunctionField.RayClass.GeometricArtinIndex k K₂ Ω₂,
        HasPrincipalDivisors k (geometricArtinStageField k K₂ Ω₂ t) :=
      fun t => (nativeStages₂ t).presentation.principalDivisors
    let _ : ∀ i : I, Finite (E i) :=
      fun i => (constantStages₁ i).finite
    let _ : ∀ i : I, Algebra (E i) (L₁ i) :=
      fun i => (constantStages₁ i).stageAlgebra
    let _ : ∀ i : I, Algebra (E i) (L₂ i) :=
      fun i => (constantStages₂ i).stageAlgebra
    let _ : ∀ i : I, IsScalarTower k (E i) (L₁ i) :=
      fun i => (constantStages₁ i).tower
    let _ : ∀ i : I, IsScalarTower k (E i) (L₂ i) :=
      fun i => (constantStages₂ i).tower
    let constantPresentations₁ : ∀ i : I,
        RayFunctionFieldData (constantStages₁ i).carrier (nativeStages₁ i).carrier :=
      fun i =>
        { ratFuncAlgebra := constantStageRatFuncAlgebra k κ Ω₁ (j₁ ≫ c₁) i.degree
          ratFuncTower := constantStageRatFuncTower k κ Ω₁ (j₁ ≫ c₁) i.degree
          functionField := constantStageFunctionField k κ Ω₁ (j₁ ≫ c₁) i.degree
          principalDivisors := constantStagePrincipalDivisors k κ Ω₁ (j₁ ≫ c₁) i.degree }
    let constantPresentations₂ : ∀ i : I,
        RayFunctionFieldData (constantStages₂ i).carrier (nativeStages₂ (θ i)).carrier :=
      fun i =>
        { ratFuncAlgebra := constantStageRatFuncAlgebra k κ Ω₂ (j₂ ≫ c₂) i.degree
          ratFuncTower := constantStageRatFuncTower k κ Ω₂ (j₂ ≫ c₂) i.degree
          functionField := constantStageFunctionField k κ Ω₂ (j₂ ≫ c₂) i.degree
          principalDivisors := constantStagePrincipalDivisors k κ Ω₂ (j₂ ≫ c₂) i.degree }
    let _ :
        ∀ i : I, Algebra (RatFunc (constantStages₁ i).carrier) (nativeStages₁ i).carrier :=
      fun i => (constantPresentations₁ i).ratFuncAlgebra
    let _ :
        ∀ i : I, Algebra (RatFunc (constantStages₂ i).carrier) (nativeStages₂ (θ i)).carrier :=
      fun i => (constantPresentations₂ i).ratFuncAlgebra
    let _ :
        ∀ i : I, IsScalarTower (constantStages₁ i).carrier
          (RatFunc (constantStages₁ i).carrier) (nativeStages₁ i).carrier :=
      fun i => (constantPresentations₁ i).ratFuncTower
    let _ :
        ∀ i : I, IsScalarTower (constantStages₂ i).carrier
          (RatFunc (constantStages₂ i).carrier) (nativeStages₂ (θ i)).carrier :=
      fun i => (constantPresentations₂ i).ratFuncTower
    let _ : ∀ i : I, FunctionField (constantStages₁ i).carrier (nativeStages₁ i).carrier :=
      fun i => (constantPresentations₁ i).functionField
    let _ : ∀ i : I,
        FunctionField (constantStages₂ i).carrier (nativeStages₂ (θ i)).carrier :=
      fun i => (constantPresentations₂ i).functionField
    let _ :
        ∀ i : I, HasPrincipalDivisors (constantStages₁ i).carrier (nativeStages₁ i).carrier :=
      fun i => (constantPresentations₁ i).principalDivisors
    let _ :
        ∀ i : I, HasPrincipalDivisors (constantStages₂ i).carrier (nativeStages₂ (θ i)).carrier :=
      fun i => (constantPresentations₂ i).principalDivisors
    let sourceModulus₁ : FunctionField.RayClass.Modulus k K₁ :=
      openSourceBoundaryModulus c₁ j₁
    let sourceModulus₂ : FunctionField.RayClass.Modulus k K₂ :=
      openSourceBoundaryModulus c₂ j₂
    let stageModuli₁ : ∀ i : I, FunctionField.RayClass.Modulus k (L₁ i) :=
      fun i => reindexAlongPlaces (L₁ i) sourceModulus₁
    let stageModuli₂ : ∀ i : I, FunctionField.RayClass.Modulus k (L₂ i) :=
      fun i => reindexAlongPlaces (L₂ i) sourceModulus₂
    let comparisonFamily : ∀ i : I,
        Comparison (nativeStages₁ i) (nativeStages₂ (θ i)) :=
      fun i => constantStageRayComparison
        (firstOriginalRatFuncAlgebra := firstRatFuncAlgebra)
        (firstOriginalRatFuncTower := firstRatFuncTower)
        (firstOriginalFunctionField := firstFunctionField)
        (secondOriginalRatFuncAlgebra := secondRatFuncAlgebra)
        (secondOriginalRatFuncTower := secondRatFuncTower)
        (secondOriginalFunctionField := secondFunctionField)
        k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ i.degree sigma p hpSigma q hpq e he
        hhyperbolic₁ hhyperbolic₂ (constantPresentations₁ i) (constantPresentations₂ i)
    ∃ (fieldEquiv : K₁ ≃+* K₂) (geometricFieldEquiv : G₁ ≃+* G₂),
      (∀ a : K₁, geometricFieldEquiv (algebraMap K₁ G₁ a) = algebraMap K₂ G₂ (fieldEquiv a)) ∧
      (∃ (i₀ : I) (hb₁ : ∀ i, i₀ ≤ i →
          ∀ w : Place k (L₁ i), ∃ z : Place k (L₁ i),
            z ≠ w ∧ stageModuli₁ i z ≠ 0) (hb₂ : ∀ i, i₀ ≤ i →
          ∀ w : Place k (L₂ i), ∃ z : Place k (L₂ i),
            z ≠ w ∧ stageModuli₂ i z ≠ 0)
        (hz₁ : m₁ ≠ 0) (hz₂ : m₂ ≠ 0),
        ∀ (i : I) (hi : i₀ ≤ i), ∃ stageFieldEquiv : L₁ i ≃+* L₂ i,
          stageFieldEquiv.toMulEquiv = (comparisonFamily i).reconstructedFunction
            (hb₁ i hi) (hb₂ i hi)
            (@reindexAlongPlaces_ne_zero k K₁ (L₁ i)
              inferInstance inferInstance inferInstance
              inferInstance inferInstance inferInstance
              (nativeBaseTowers₁ i) (nativeFiniteDimensionals₁ i)
              sourceModulus₁ hz₁) (@reindexAlongPlaces_ne_zero k K₂ (L₂ i)
              inferInstance inferInstance inferInstance
              inferInstance inferInstance inferInstance
              (nativeBaseTowers₂ (θ i)) (nativeFiniteDimensionals₂ (θ i))
              sourceModulus₂ hz₂) ∧
          (∀ a : K₁, stageFieldEquiv (algebraMap K₁ (L₁ i) a) =
            algebraMap K₂ (L₂ i) (fieldEquiv a)) ∧
          ∀ x : L₁ i, geometricFieldEquiv (inc₁ i x) = inc₂ i (stageFieldEquiv x)) ∧
      ∀ (P : Place k K₁) (a : K₁), (v₀ P).ord (fieldEquiv a) = P.ord a

include hthree in
/-- Reconstruct the original function field and its geometric constant
extension from the marked mixed isomorphism. Their inclusions commute,
and every stage in one cofinal tail is the prescribed reconstructed ray
function, compatible with both inclusions. The original place orders are
preserved. The witnesses `hb₁` and `hb₂` supply the second boundary place
needed by each stage reconstruction; `hz₁` and `hz₂` retain nonzero moduli. -/
theorem exists_markedFieldEquiv_with_constantStages :
    markedFieldReconstructionWithConstantStagesStatement
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂)
      (c₁ := c₁) (c₂ := c₂) (j₁ := j₁) (j₂ := j₂)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
      (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂) := by
  delta markedFieldReconstructionWithConstantStagesStatement
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra secondBaseAlgebra firstClosureBaseAlgebra secondClosureBaseAlgebra
    firstClosureBaseTower secondClosureBaseTower firstSourcePresentation secondSourcePresentation
    firstRatFuncAlgebra secondRatFuncAlgebra firstRatFuncTower secondRatFuncTower
    firstFunctionField secondFunctionField
    nativeStages₁ nativeStages₂ constantStages₁ constantStages₂
    nativeBaseTowers₁ nativeFiniteDimensionals₁ nativeRatFuncAlgebras₁ nativeRatFuncTowers₁
    nativeFunctionFields₁ nativePrincipalDivisors₁
    nativeBaseTowers₂ nativeFiniteDimensionals₂ nativeRatFuncAlgebras₂ nativeRatFuncTowers₂
    nativeFunctionFields₂ nativePrincipalDivisors₂
    constantsFinite firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower
    constantPresentations₁ constantPresentations₂
    firstStageRatFuncAlgebras secondStageRatFuncAlgebras firstStageRatFuncTowers
    secondStageRatFuncTowers firstStageFunctionFields secondStageFunctionFields
    firstStagePrincipalDivisors secondStagePrincipalDivisors
    sourceModulus₁ sourceModulus₂ stageModuli₁ stageModuli₂
    comparisonFamily
  let rayFamily := fun i : I => (comparisonFamily i).ray
  let placeFamily := fun i : I => (comparisonFamily i).places
  let closureFamily := fun i : I => (comparisonFamily i).localClosure
  let degreeFamily := fun i : I => (comparisonFamily i).degree
  let : Algebra k K₁ := firstBaseAlgebra
  let : Algebra k K₂ := secondBaseAlgebra
  let : Algebra k Ω₁ := firstClosureBaseAlgebra
  let : Algebra k Ω₂ := secondClosureBaseAlgebra
  let : IsScalarTower k K₁ Ω₁ := firstClosureBaseTower
  let : IsScalarTower k K₂ Ω₂ := secondClosureBaseTower
  have hthreePlaces := @geometricBoundaryPlace_encard_ge_three
    k κ inferInstance inferInstance inferInstance inferInstance inferInstance
    X₁ U₁ inferInstance inferInstance c₁ inferInstance inferInstance inferInstance
    j₁ inferInstance Ω₁ inferInstance inferInstance firstClosureBaseAlgebra inferInstance
    hthree firstClosureBaseTower
  let targetField (i : I) := native k Ω₂ c₂ j₂ i.degree
  let targetConstants (i : I) := constants k κ Ω₂ c₂ j₂ i.degree
  let targetPresentation (i : I) :
      RayFunctionFieldData (targetConstants i).carrier (targetField i).carrier :=
    constantPresentations₂ i
  let : ∀ i : I, Algebra (RatFunc (targetConstants i).carrier) (targetField i).carrier :=
    fun i => (targetPresentation i).ratFuncAlgebra
  have : ∀ i : I, IsScalarTower (targetConstants i).carrier
      (RatFunc (targetConstants i).carrier) (targetField i).carrier :=
    fun i => (targetPresentation i).ratFuncTower
  have : ∀ i : I, FunctionField (targetConstants i).carrier (targetField i).carrier :=
    fun i => (targetPresentation i).functionField
  have : ∀ i : I, HasPrincipalDivisors (targetConstants i).carrier (targetField i).carrier :=
    fun i => (targetPresentation i).principalDivisors
  have cofinal := AnabelianGeometry.FunctionField.exists_cofinalReconstructedFieldEquiv
    k K₁ Ω₁ k K₂ Ω₂ sourceModulus₁ sourceModulus₂
    (openSourceBoundaryModulus_le_one c₁ j₁) (openSourceBoundaryModulus_le_one c₂ j₂)
    placeFamily rayFamily
  have cofinalWithClosure := cofinal (by
    intro i
    have supplied := closureFamily i
    dsimp (config := { zetaDelta := true, instances := true }) only
      [LocalClosure, LocalClosureOfFields, RayGroup, nativeStages₁, nativeStages₂, native,
        placeFamily, rayFamily, geometricArtinStageField, RayFunctionFieldData.ofFiniteExtension,
        stageRatFuncAlgebra, stageRatFuncTower, stageFunctionField, stagePrincipalDivisors]
      at supplied ⊢
    with_reducible exact supplied)
  have cofinalWithDegree := cofinalWithClosure (by
    intro i
    have supplied := degreeFamily i
    dsimp (config := { zetaDelta := true, instances := true }) only
      [Degree, RayGroup, nativeStages₁, nativeStages₂, native, rayFamily, geometricArtinStageField,
        RayFunctionFieldData.ofFiniteExtension, stageRatFuncAlgebra, stageRatFuncTower,
        stageFunctionField, stagePrincipalDivisors] at supplied ⊢
    with_reducible exact supplied)
  have cofinalWithPlaces := cofinalWithDegree (by
    intro i l hil w
    have supplied := hplaces i l hil w
    dsimp (config := { zetaDelta := true, instances := true }) only
      [placeFamily, comparisonFamily, constantStageRayComparison, constantStageRayPlaces, native,
        geometricArtinStageField, geometricArtinIndexOrderIso,
        RayFunctionFieldData.ofFiniteExtension,
        DFunLike.coe, instFunLikeOrderIso, RelIso.instFunLike, EquivLike.coe, Equiv.instEquivLike]
      at supplied ⊢
    with_reducible exact supplied)
  have cofinalWithModulus := cofinalWithPlaces (by
    intro i w
    have supplied := hmodulus i w
    dsimp (config := { zetaDelta := true, instances := true }) only
      [placeFamily, comparisonFamily, constantStageRayComparison, constantStageRayPlaces, native,
        geometricArtinStageField, geometricArtinIndexOrderIso,
        RayFunctionFieldData.ofFiniteExtension,
        DFunLike.coe, instFunLikeOrderIso, RelIso.instFunLike, EquivLike.coe, Equiv.instEquivLike]
      at supplied ⊢
    with_reducible exact supplied)
  have cofinalWithArtin := cofinalWithModulus (by
    intro i l hil
    have supplied := hartin i l hil
    dsimp (config := { zetaDelta := true, instances := true }) only
      [RestrictedTransferStatement, nativeRestrictedRayTransferStatement,
        ConstantStageRayData.RestrictedProduct, RayGroup, LocalClosure, LocalClosureOfFields,
        Degree, AnabelianGeometry.FunctionField.HasOtherRayBoundaryPlace,
        placeFamily, rayFamily, comparisonFamily,
        constantStageRayComparison, constantStageRayPlaces,
        constantStageNativeRayPlaceEquivFamily, constantStageNativeRayEquivFamily,
        originalRestrictedRayTransition, native, RayFunctionFieldData.ofFiniteExtension,
        RayFunctionFieldData.ofInstances, inferInstance,
        geometricArtinStageField, geometricArtinIndexOrderIso, stageRatFuncAlgebra,
        stageRatFuncTower, stageFunctionField, stagePrincipalDivisors,
        DFunLike.coe, instFunLikeOrderIso, RelIso.instFunLike, EquivLike.coe, Equiv.instEquivLike]
      at supplied ⊢
    with_reducible exact supplied)
  have cofinalEquivalence := cofinalWithArtin (by
    dsimp (config := { zetaDelta := true, instances := true }) only
      [geometricBoundaryConstants, constantAlgebra, sourceModulus₁,
        Scheme.Hom.functionFieldAlgebra, baseToFunctionField, inferInstance] at hthreePlaces ⊢
    with_reducible exact hthreePlaces)
  obtain ⟨i₀, cofinalTail⟩ := cofinalEquivalence
  obtain ⟨hb₁, hb₂, hz₁, hz₂, ΦGeom, hstages, _horderGeom, _hboundaryGeom⟩ := cofinalTail
  have firstStage := hstages i₀ (show i₀ ≤ i₀ from le_rfl)
  obtain ⟨Φ₀, hΦ₀, hΦGeom₀⟩ := firstStage
  have : FiniteDimensional K₁ (L₁ i₀) := nativeFiniteDimensionals₁ i₀
  have : FiniteDimensional K₂ (L₂ i₀) := nativeFiniteDimensionals₂ (θ i₀)
  let Θ := constantStageGaloisEquiv k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) i₀.degree
  have modulus_ne₁ : stageModuli₁ i₀ ≠ 0 :=
    @reindexAlongPlaces_ne_zero k K₁ (L₁ i₀) inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
      (nativeBaseTowers₁ i₀) (nativeFiniteDimensionals₁ i₀) sourceModulus₁ hz₁
  have modulus_ne₂ : stageModuli₂ i₀ ≠ 0 :=
    @reindexAlongPlaces_ne_zero k K₂ (L₂ i₀) inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
      (nativeBaseTowers₂ (θ i₀)) (nativeFiniteDimensionals₂ (θ i₀)) sourceModulus₂ hz₂
  have hdeck (τ : Gal(L₁ i₀/K₁)) (x : L₁ i₀) : Φ₀ (τ x) = Θ τ (Φ₀ x) := by
    obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hlabel⟩ := constantStageGaloisEquiv_exists_lifts
      k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) i₀.degree τ
    have h := constantStageReconstructedFunction_conjugation
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
      i₀ (hb₁ i₀ le_rfl) (hb₂ i₀ le_rfl)
      modulus_ne₁
      modulus_ne₂
      σ₁ σ₂ hlabel x
    dsimp (config := { instances := true }) only
      [finiteGaloisStageAction, geometricArtinStageField, geometricArtinIndexOrderIso,
        DFunLike.coe, instFunLikeOrderIso, RelIso.instFunLike, EquivLike.coe, Equiv.instEquivLike]
      at h
    rw [hσ₁, hσ₂] at h
    change Φ₀.toMulEquiv (τ x) = Θ τ (Φ₀.toMulEquiv x)
    rw [hΦ₀]
    dsimp (config := { zetaDelta := true, instances := true }) only
      [placeFamily, rayFamily, comparisonFamily, constantStageRayComparison, constantStageRayPlaces,
        constantStageNativeRayPlaceEquivFamily, constantStageNativeRayEquivFamily,
        native, RayFunctionFieldData.ofFiniteExtension, RayFunctionFieldData.ofInstances,
        inferInstance, geometricArtinStageField, geometricArtinIndexOrderIso,
        stageRatFuncAlgebra, stageRatFuncTower, stageFunctionField, stagePrincipalDivisors,
        DFunLike.coe, instFunLikeOrderIso, RelIso.instFunLike, EquivLike.coe, Equiv.instEquivLike]
      at h ⊢
    with_reducible exact h
  have descent := @FieldTheory.exists_unique_galoisEquivariantBaseEquiv
    K₁ K₂ (L₁ i₀) (L₂ i₀) inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance (nativeFiniteDimensionals₁ i₀) (nativeFiniteDimensionals₂ (θ i₀))
    inferInstance inferInstance Φ₀ Θ hdeck
  obtain ⟨Φ, hΦ₀base, _hunique⟩ := descent
  have hΦGeombase (a : K₁) : ΦGeom (algebraMap K₁ G₁ a) = algebraMap K₂ G₂ (Φ a) := by
    calc
      ΦGeom (algebraMap K₁ G₁ a) = ΦGeom (inc₁ i₀ (algebraMap K₁ (L₁ i₀) a)) :=
        congrArg ΦGeom ((inc₁ i₀).commutes a).symm
      _ = inc₂ i₀ (Φ₀ (algebraMap K₁ (L₁ i₀) a)) := hΦGeom₀ _
      _ = inc₂ i₀ (algebraMap K₂ (L₂ i₀) (Φ a)) := congrArg (inc₂ i₀) (hΦ₀base a)
      _ = algebraMap K₂ G₂ (Φ a) := (inc₂ i₀).commutes (Φ a)
  have hord (P : Place k K₁) (a : K₁) : (v₀ P).ord (Φ a) = P.ord a := by
    obtain ⟨w, hw⟩ := Place.exists_restrict_eq (M := L₁ i₀) P
    have stageOrder := reconstructedRayFunction_order (stageModuli₁ i₀) (stageModuli₂ i₀)
      (placeFamily i₀) (rayFamily i₀)
    have stageOrderWithClosure := stageOrder (by
      have supplied := closureFamily i₀
      dsimp (config := { zetaDelta := true, instances := true }) only
        [LocalClosure, LocalClosureOfFields, RayGroup, nativeStages₁, nativeStages₂, native,
          placeFamily, rayFamily, geometricArtinStageField, RayFunctionFieldData.ofFiniteExtension,
          stageRatFuncAlgebra, stageRatFuncTower, stageFunctionField, stagePrincipalDivisors]
        at supplied ⊢
      with_reducible exact supplied)
    have h := stageOrderWithClosure (by
      have supplied := degreeFamily i₀
      dsimp (config := { zetaDelta := true, instances := true }) only
        [Degree, RayGroup, nativeStages₁, nativeStages₂, native, rayFamily,
          geometricArtinStageField,
          RayFunctionFieldData.ofFiniteExtension, stageRatFuncAlgebra, stageRatFuncTower,
          stageFunctionField, stagePrincipalDivisors] at supplied ⊢
      with_reducible exact supplied)
      (hb₁ i₀ le_rfl) (hb₂ i₀ le_rfl) modulus_ne₁ modulus_ne₂
      (algebraMap K₁ (L₁ i₀) a) w
    have orderAtStage :
        ((placeFamily i₀) w).ord (Φ₀ (algebraMap K₁ (L₁ i₀) a)) =
          w.ord (algebraMap K₁ (L₁ i₀) a) := by
      have orderOfImage := congrArg
        (fun ψ : L₁ i₀ ≃* L₂ i₀ => ((placeFamily i₀) w).ord (ψ (algebraMap K₁ (L₁ i₀) a)))
        hΦ₀
      refine orderOfImage.trans ?_
      dsimp (config := { zetaDelta := true, instances := true }) only
        [stageModuli₁, stageModuli₂, placeFamily, rayFamily, comparisonFamily,
          constantStageRayComparison, native, RayFunctionFieldData.ofFiniteExtension,
          geometricArtinStageField, geometricArtinIndexOrderIso, stageRatFuncAlgebra,
          stageRatFuncTower, stageFunctionField, stagePrincipalDivisors,
          DFunLike.coe, instFunLikeOrderIso, RelIso.instFunLike, EquivLike.coe, Equiv.instEquivLike]
        at h ⊢
      with_reducible exact h
    let targetPlace : Place k (L₂ i₀) := placeFamily i₀ w
    have : IsScalarTower k K₂ (L₂ i₀) := nativeBaseTowers₂ (θ i₀)
    have restriction : v₀ (w.restrict K₁) = targetPlace.restrict K₂ := by
      have supplied := constantStageRayPlaceEquiv_restrict_original
        k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ i₀.degree sigma p hpSigma q hpq e he
        hhyperbolic₁ hhyperbolic₂ w
      dsimp (config := { zetaDelta := true, instances := true }) only
        [targetPlace, placeFamily, comparisonFamily, constantStageRayComparison, native,
          geometricArtinStageField, geometricArtinIndexOrderIso,
          DFunLike.coe, instFunLikeOrderIso, RelIso.instFunLike, EquivLike.coe, Equiv.instEquivLike]
        at supplied ⊢
      with_reducible exact supplied
    calc
      (v₀ P).ord (Φ a) = (targetPlace.restrict K₂).ord (Φ a) :=
        congrArg (fun w' : Place k K₂ => w'.ord (Φ a))
          ((congrArg (fun w' => v₀ w') hw.symm).trans restriction)
      _ = targetPlace.ord (algebraMap K₂ (L₂ i₀) (Φ a)) :=
        (ord_fullConstantDegreeStage_algebraMap k K₂ Ω₂ i₀.degree targetPlace (Φ a)).symm
      _ = targetPlace.ord (Φ₀ (algebraMap K₁ (L₁ i₀) a)) :=
        congrArg (fun z : L₂ i₀ => targetPlace.ord z) (hΦ₀base a).symm
      _ = w.ord (algebraMap K₁ (L₁ i₀) a) := orderAtStage
      _ = (w.restrict K₁).ord a := ord_fullConstantDegreeStage_algebraMap k K₁ Ω₁ i₀.degree w a
      _ = P.ord a := congrArg (fun w' : Place k K₁ => w'.ord a) hw
  have boundary₁ (i : I) (hi : i₀ ≤ i) :
      ∀ w : Place k (L₁ i), ∃ z : Place k (L₁ i), z ≠ w ∧ stageModuli₁ i z ≠ 0 := by
    have supplied := hb₁ i hi
    dsimp (config := { zetaDelta := true, instances := true }) only
      [stageModuli₁, AnabelianGeometry.FunctionField.HasOtherRayBoundaryPlace] at supplied ⊢
    with_reducible exact supplied
  have boundary₂ (i : I) (hi : i₀ ≤ i) :
      ∀ w : Place k (L₂ i), ∃ z : Place k (L₂ i), z ≠ w ∧ stageModuli₂ i z ≠ 0 := by
    have supplied := hb₂ i hi
    dsimp (config := { zetaDelta := true, instances := true }) only
      [stageModuli₂, AnabelianGeometry.FunctionField.HasOtherRayBoundaryPlace] at supplied ⊢
    with_reducible exact supplied
  refine ⟨Φ, ΦGeom, hΦGeombase, ?_, hord⟩
  refine Exists.intro i₀ ?_
  refine Exists.intro boundary₁ ?_
  refine Exists.intro boundary₂ ?_
  refine Exists.intro hz₁ ?_
  refine Exists.intro hz₂ ?_
  intro i hi
  have retainedStage := hstages i hi
  obtain ⟨Φi, hΦi, hΦGeomi⟩ := retainedStage
  let stageIso : L₁ i ≃+* L₂ i := by
    with_reducible exact Φi
  refine ⟨?_, ?_⟩
  · with_reducible exact stageIso
  refine ⟨?_, ?_⟩
  · change Φi.toMulEquiv = _
    refine hΦi.trans ?_
    dsimp (config := { zetaDelta := true }) only
      [Comparison.reconstructedFunction, comparisonFamily, stageModuli₁, stageModuli₂,
        placeFamily, rayFamily]
    dsimp (config := { instances := true }) only
      [nativeStages₁, nativeStages₂, native, geometricArtinStageField,
        RayFunctionFieldData.ofFiniteExtension, stageRatFuncAlgebra, inferInstance]
  refine ⟨?_, ?_⟩
  · intro a
    apply (inc₂ i).injective
    calc
      inc₂ i (Φi (algebraMap K₁ (L₁ i) a)) =
          ΦGeom (inc₁ i (algebraMap K₁ (L₁ i) a)) := (hΦGeomi _).symm
      _ = ΦGeom (algebraMap K₁ G₁ a) := congrArg ΦGeom ((inc₁ i).commutes a)
      _ = algebraMap K₂ G₂ (Φ a) := hΦGeombase a
      _ = inc₂ i (algebraMap K₂ (L₂ i) (Φ a)) := ((inc₂ i).commutes (Φ a)).symm
  · exact hΦGeomi

include hthree in
/-- Realize the reconstructed fields by semilinear isomorphisms of the
proper compactifications and affine opens. All cofinal-stage formulas and
place orders are retained, together with the constant-field automorphism,
the recovered closed-point map, and the original generic-source square. -/
theorem exists_markedSchemeIso_with_constantStages :
    let _ : IsLocallyNoetherian X₁ :=
      LocallyOfFiniteType.isLocallyNoetherian c₁
    let _ : IsLocallyNoetherian X₂ :=
      LocallyOfFiniteType.isLocallyNoetherian c₂
    let _ : IsLocallyNoetherian U₁ :=
      isLocallyNoetherian_of_isOpenImmersion j₁
    let _ : IsLocallyNoetherian U₂ :=
      isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField :=
      (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k U₂.functionField :=
      (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let firstSourcePresentation :=
      CurveModel.genericFieldSourceRatFuncAlgebra (j₁ ≫ c₁) p₁
        (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
    let secondSourcePresentation :=
      CurveModel.genericFieldSourceRatFuncAlgebra (j₂ ≫ c₂) p₂
        (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂))
    let firstRatFuncAlgebra : Algebra (RatFunc k) K₁ :=
      firstSourcePresentation.val
    let secondRatFuncAlgebra : Algebra (RatFunc k) K₂ :=
      secondSourcePresentation.val
    let firstRatFuncTower : IsScalarTower k (RatFunc k) K₁ :=
      firstSourcePresentation.property.1
    let secondRatFuncTower : IsScalarTower k (RatFunc k) K₂ :=
      secondSourcePresentation.property.1
    let firstFunctionField : FunctionField k K₁ :=
      firstSourcePresentation.property.2.1
    let secondFunctionField : FunctionField k K₂ :=
      secondSourcePresentation.property.2.1
    let nativeStages₁ : I → Data k :=
      fun i => native k Ω₁ c₁ j₁ i.degree
    let nativeStages₂ : GeometricArtinIndex k K₂ Ω₂ → Data k :=
      fun i => native k Ω₂ c₂ j₂ i.degree
    let constantStages₁ : ∀ i : I, Constants (nativeStages₁ i) :=
      fun i => constants k κ Ω₁ c₁ j₁ i.degree
    let constantStages₂ : ∀ i : I, Constants (nativeStages₂ (θ i)) :=
      fun i => constants k κ Ω₂ c₂ j₂ i.degree
    let nativeBaseTowers₁ : ∀ t : I,
        IsScalarTower k K₁ (geometricArtinStageField k K₁ Ω₁ t) :=
      fun t => IntermediateField.isScalarTower (geometricArtinStageField k K₁ Ω₁
          t).toIntermediateField
    let nativeFiniteDimensionals₁ : ∀ t : I,
        FiniteDimensional K₁ (geometricArtinStageField k K₁ Ω₁ t) :=
      fun t => (geometricArtinStageField k K₁ Ω₁ t).finiteDimensional
    let _ : ∀ t : I,
        Algebra (RatFunc k) (geometricArtinStageField k K₁ Ω₁ t) :=
      fun t => (nativeStages₁ t).presentation.ratFuncAlgebra
    let _ : ∀ t : I,
        IsScalarTower k (RatFunc k) (geometricArtinStageField k K₁ Ω₁ t) :=
      fun t => (nativeStages₁ t).presentation.ratFuncTower
    let _ : ∀ t : I,
        FunctionField k (geometricArtinStageField k K₁ Ω₁ t) :=
      fun t => (nativeStages₁ t).presentation.functionField
    let _ : ∀ t : I,
        HasPrincipalDivisors k (geometricArtinStageField k K₁ Ω₁ t) :=
      fun t => (nativeStages₁ t).presentation.principalDivisors
    let nativeBaseTowers₂ : ∀ t : FunctionField.RayClass.GeometricArtinIndex k K₂ Ω₂,
        IsScalarTower k K₂ (geometricArtinStageField k K₂ Ω₂ t) :=
      fun t => IntermediateField.isScalarTower (geometricArtinStageField k K₂ Ω₂
          t).toIntermediateField
    let nativeFiniteDimensionals₂ : ∀ t : FunctionField.RayClass.GeometricArtinIndex k K₂ Ω₂,
        FiniteDimensional K₂ (geometricArtinStageField k K₂ Ω₂ t) :=
      fun t => (geometricArtinStageField k K₂ Ω₂ t).finiteDimensional
    let _ : ∀ t : FunctionField.RayClass.GeometricArtinIndex k K₂ Ω₂,
        Algebra (RatFunc k) (geometricArtinStageField k K₂ Ω₂ t) :=
      fun t => (nativeStages₂ t).presentation.ratFuncAlgebra
    let _ : ∀ t : FunctionField.RayClass.GeometricArtinIndex k K₂ Ω₂,
        IsScalarTower k (RatFunc k) (geometricArtinStageField k K₂ Ω₂ t) :=
      fun t => (nativeStages₂ t).presentation.ratFuncTower
    let _ : ∀ t : FunctionField.RayClass.GeometricArtinIndex k K₂ Ω₂,
        FunctionField k (geometricArtinStageField k K₂ Ω₂ t) :=
      fun t => (nativeStages₂ t).presentation.functionField
    let _ : ∀ t : FunctionField.RayClass.GeometricArtinIndex k K₂ Ω₂,
        HasPrincipalDivisors k (geometricArtinStageField k K₂ Ω₂ t) :=
      fun t => (nativeStages₂ t).presentation.principalDivisors
    let _ : ∀ i : I, Finite (E i) :=
      fun i => (constantStages₁ i).finite
    let _ : ∀ i : I, Algebra (E i) (L₁ i) :=
      fun i => (constantStages₁ i).stageAlgebra
    let _ : ∀ i : I, Algebra (E i) (L₂ i) :=
      fun i => (constantStages₂ i).stageAlgebra
    let _ : ∀ i : I, IsScalarTower k (E i) (L₁ i) :=
      fun i => (constantStages₁ i).tower
    let _ : ∀ i : I, IsScalarTower k (E i) (L₂ i) :=
      fun i => (constantStages₂ i).tower
    let constantPresentations₁ : ∀ i : I,
        RayFunctionFieldData (constantStages₁ i).carrier (nativeStages₁ i).carrier :=
      fun i =>
        { ratFuncAlgebra := constantStageRatFuncAlgebra k κ Ω₁ (j₁ ≫ c₁) i.degree
          ratFuncTower := constantStageRatFuncTower k κ Ω₁ (j₁ ≫ c₁) i.degree
          functionField := constantStageFunctionField k κ Ω₁ (j₁ ≫ c₁) i.degree
          principalDivisors := constantStagePrincipalDivisors k κ Ω₁ (j₁ ≫ c₁) i.degree }
    let constantPresentations₂ : ∀ i : I,
        RayFunctionFieldData (constantStages₂ i).carrier (nativeStages₂ (θ i)).carrier :=
      fun i =>
        { ratFuncAlgebra := constantStageRatFuncAlgebra k κ Ω₂ (j₂ ≫ c₂) i.degree
          ratFuncTower := constantStageRatFuncTower k κ Ω₂ (j₂ ≫ c₂) i.degree
          functionField := constantStageFunctionField k κ Ω₂ (j₂ ≫ c₂) i.degree
          principalDivisors := constantStagePrincipalDivisors k κ Ω₂ (j₂ ≫ c₂) i.degree }
    let _ :
        ∀ i : I, Algebra (RatFunc (constantStages₁ i).carrier) (nativeStages₁ i).carrier :=
      fun i => (constantPresentations₁ i).ratFuncAlgebra
    let _ :
        ∀ i : I, Algebra (RatFunc (constantStages₂ i).carrier) (nativeStages₂ (θ i)).carrier :=
      fun i => (constantPresentations₂ i).ratFuncAlgebra
    let _ :
        ∀ i : I, IsScalarTower (constantStages₁ i).carrier
          (RatFunc (constantStages₁ i).carrier) (nativeStages₁ i).carrier :=
      fun i => (constantPresentations₁ i).ratFuncTower
    let _ :
        ∀ i : I, IsScalarTower (constantStages₂ i).carrier
          (RatFunc (constantStages₂ i).carrier) (nativeStages₂ (θ i)).carrier :=
      fun i => (constantPresentations₂ i).ratFuncTower
    let _ : ∀ i : I, FunctionField (constantStages₁ i).carrier (nativeStages₁ i).carrier :=
      fun i => (constantPresentations₁ i).functionField
    let _ : ∀ i : I,
        FunctionField (constantStages₂ i).carrier (nativeStages₂ (θ i)).carrier :=
      fun i => (constantPresentations₂ i).functionField
    let _ :
        ∀ i : I, HasPrincipalDivisors (constantStages₁ i).carrier (nativeStages₁ i).carrier :=
      fun i => (constantPresentations₁ i).principalDivisors
    let _ :
        ∀ i : I, HasPrincipalDivisors (constantStages₂ i).carrier (nativeStages₂ (θ i)).carrier :=
      fun i => (constantPresentations₂ i).principalDivisors
    let sourceModulus₁ : FunctionField.RayClass.Modulus k K₁ :=
      openSourceBoundaryModulus c₁ j₁
    let sourceModulus₂ : FunctionField.RayClass.Modulus k K₂ :=
      openSourceBoundaryModulus c₂ j₂
    let stageModuli₁ : ∀ i : I, FunctionField.RayClass.Modulus k (L₁ i) :=
      fun i => reindexAlongPlaces (L₁ i) sourceModulus₁
    let stageModuli₂ : ∀ i : I, FunctionField.RayClass.Modulus k (L₂ i) :=
      fun i => reindexAlongPlaces (L₂ i) sourceModulus₂
    let comparisonFamily : ∀ i : I,
        Comparison (nativeStages₁ i) (nativeStages₂ (θ i)) :=
      fun i => constantStageRayComparison
        (firstOriginalRatFuncAlgebra := firstRatFuncAlgebra)
        (firstOriginalRatFuncTower := firstRatFuncTower)
        (firstOriginalFunctionField := firstFunctionField)
        (secondOriginalRatFuncAlgebra := secondRatFuncAlgebra)
        (secondOriginalRatFuncTower := secondRatFuncTower)
        (secondOriginalFunctionField := secondFunctionField)
        k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ i.degree sigma p hpSigma q hpq e he
        hhyperbolic₁ hhyperbolic₂ (constantPresentations₁ i) (constantPresentations₂ i)
    ∃ (fieldEquiv : K₁ ≃+* K₂) (geometricFieldEquiv : G₁ ≃+* G₂),
      (∀ a : K₁, geometricFieldEquiv (algebraMap K₁ G₁ a) = algebraMap K₂ G₂ (fieldEquiv a)) ∧
      (∃ (i₀ : I) (hb₁ : ∀ i, i₀ ≤ i →
          ∀ w : Place k (L₁ i), ∃ z : Place k (L₁ i),
            z ≠ w ∧ stageModuli₁ i z ≠ 0) (hb₂ : ∀ i, i₀ ≤ i →
          ∀ w : Place k (L₂ i), ∃ z : Place k (L₂ i),
            z ≠ w ∧ stageModuli₂ i z ≠ 0)
        (hz₁ : m₁ ≠ 0) (hz₂ : m₂ ≠ 0),
        ∀ (i : I) (hi : i₀ ≤ i), ∃ stageFieldEquiv : L₁ i ≃+* L₂ i,
          stageFieldEquiv.toMulEquiv = (comparisonFamily i).reconstructedFunction
            (hb₁ i hi) (hb₂ i hi)
            (@reindexAlongPlaces_ne_zero k K₁ (L₁ i)
              inferInstance inferInstance inferInstance
              inferInstance inferInstance inferInstance
              (nativeBaseTowers₁ i) (nativeFiniteDimensionals₁ i)
              sourceModulus₁ hz₁) (@reindexAlongPlaces_ne_zero k K₂ (L₂ i)
              inferInstance inferInstance inferInstance
              inferInstance inferInstance inferInstance
              (nativeBaseTowers₂ (θ i)) (nativeFiniteDimensionals₂ (θ i))
              sourceModulus₂ hz₂) ∧
          (∀ a : K₁, stageFieldEquiv (algebraMap K₁ (L₁ i) a) =
            algebraMap K₂ (L₂ i) (fieldEquiv a)) ∧
          ∀ x : L₁ i, geometricFieldEquiv (inc₁ i x) = inc₂ i (stageFieldEquiv x)) ∧
      (∀ (P : Place k K₁) (a : K₁), (v₀ P).ord (fieldEquiv a) = P.ord a) ∧
      ∃ constantEquiv : k ≃+* k,
        (∀ a : k, fieldEquiv (algebraMap k K₁ a) = algebraMap k K₂ (constantEquiv a)) ∧
        ∃ (compactificationIso : X₁ ≅ X₂) (openIso : U₁ ≅ U₂),
          (compactificationIso.hom ≫ c₂ ≫
            Spec.map (CommRingCat.ofHom constantEquiv.toRingHom) = c₁) ∧
          (∀ x : closedPoints X₁, compactificationIso.hom x.val = (eX x).val) ∧
          (openIso.hom ≫ j₂ = j₁ ≫ compactificationIso.hom) ∧
          p₁ ≫ openIso.hom =
            Spec.map (CommRingCat.ofHom fieldEquiv.symm.toRingHom) ≫ p₂ := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra secondBaseAlgebra firstClosureBaseAlgebra secondClosureBaseAlgebra
    firstClosureBaseTower secondClosureBaseTower firstSourcePresentation secondSourcePresentation
    firstRatFuncAlgebra secondRatFuncAlgebra firstRatFuncTower secondRatFuncTower
    firstFunctionField secondFunctionField
    nativeStages₁ nativeStages₂ constantStages₁ constantStages₂
    nativeBaseTowers₁ nativeFiniteDimensionals₁ nativeRatFuncAlgebras₁ nativeRatFuncTowers₁
    nativeFunctionFields₁ nativePrincipalDivisors₁
    nativeBaseTowers₂ nativeFiniteDimensionals₂ nativeRatFuncAlgebras₂ nativeRatFuncTowers₂
    nativeFunctionFields₂ nativePrincipalDivisors₂
    constantsFinite firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower
    constantPresentations₁ constantPresentations₂
    firstStageRatFuncAlgebras secondStageRatFuncAlgebras firstStageRatFuncTowers
    secondStageRatFuncTowers firstStageFunctionFields secondStageFunctionFields
    firstStagePrincipalDivisors secondStagePrincipalDivisors
    sourceModulus₁ sourceModulus₂ stageModuli₁ stageModuli₂
    comparisonFamily
  obtain ⟨Φ, ΦGeom, hΦGeombase, hstages, hord⟩ :=
    exists_markedFieldEquiv_with_constantStages k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
      sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ hthree
  let hp₁ : (p₁ ≫ j₁) ≫ c₁ = Spec.map (CommRingCat.ofHom (algebraMap k K₁)) :=
    (Category.assoc p₁ j₁ c₁).trans (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
  let hp₂ : (p₂ ≫ j₂) ≫ c₂ = Spec.map (CommRingCat.ofHom (algebraMap k K₂)) :=
    (Category.assoc p₂ j₂ c₂).trans (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂))
  let N₁ := CurveModel.ofGenericFieldSource c₁ (p₁ ≫ j₁) hp₁
  let N₂ := CurveModel.ofGenericFieldSource c₂ (p₂ ≫ j₂) hp₂
  have hplaces₁ : N₁.placeEquiv = openSourcePlaceEquiv c₁ j₁ :=
    genericSourceCurveModel_placeEquiv c₁ (p₁ ≫ j₁) hp₁
  have hplaces₂ : N₂.placeEquiv = openSourcePlaceEquiv c₂ j₂ :=
    genericSourceCurveModel_placeEquiv c₂ (p₂ ≫ j₂) hp₂
  have hboundary (P : Place k K₁) : P ∈ N₁.openBoundaryPlaces j₁ ↔
      v₀ P ∈ N₂.openBoundaryPlaces j₂ := by
    obtain ⟨x, rfl⟩ := (openSourcePlaceEquiv c₁ j₁).surjective P
    have hx₁ : (N₁.placeEquiv.symm (openSourcePlaceEquiv c₁ j₁ x) : closedPoints X₁) = x :=
      (congrArg (fun placeEquiv : closedPoints X₁ ≃ Place k K₁ =>
        placeEquiv.symm (openSourcePlaceEquiv c₁ j₁ x)) hplaces₁).trans
        ((openSourcePlaceEquiv c₁ j₁).symm_apply_apply x)
    have hvx : v₀ (openSourcePlaceEquiv c₁ j₁ x) = openSourcePlaceEquiv c₂ j₂ (eX x) :=
      originalFirstPlaceEquiv_apply c₁ j₁ c₂ j₂ eX x
    have hx₂ :
        (N₂.placeEquiv.symm (v₀ (openSourcePlaceEquiv c₁ j₁ x)) : closedPoints X₂) = eX x := by
      rw [hvx]
      exact (congrArg (fun placeEquiv : closedPoints X₂ ≃ Place k K₂ =>
        placeEquiv.symm (openSourcePlaceEquiv c₂ j₂ (eX x))) hplaces₂).trans
        ((openSourcePlaceEquiv c₂ j₂).symm_apply_apply (eX x))
    change ((N₁.placeEquiv.symm (openSourcePlaceEquiv c₁ j₁ x)) : closedPoints X₁).val ∉
        Set.range j₁ ↔
      ((N₂.placeEquiv.symm (v₀ (openSourcePlaceEquiv c₁ j₁ x))) : closedPoints X₂).val ∉
        Set.range j₂
    rw [hx₁, hx₂]
    exact closedBaseEquivOfMarkedSigma_boundary
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x
  let : IsOpenImmersion (show U₁ ⟶ N₁.C from j₁) := ‹IsOpenImmersion j₁›
  let : IsOpenImmersion (show U₂ ⟶ N₂.C from j₂) := ‹IsOpenImmersion j₂›
  obtain ⟨Ψ, hΨ, τ, hτ, eC, heC, hfield, hpoint, u, hu⟩ :=
    FunctionField.exists_openSchemeIso_of_multiplicativeExtension_over_finite_constants
      («K₁» := k) («K₂» := k) rfl Φ.toMulEquiv v₀ hord
      (algebraMap K₁ G₁) (algebraMap K₂ G₂) ΦGeom hΦGeombase N₁ N₂
      (U₁ := U₁) (U₂ := U₂) j₁ j₂ hboundary
  have hΨΦ : Ψ = Φ := by
    apply RingEquiv.ext
    intro a
    exact congrArg (fun f : K₁ ≃* K₂ => f a) hΨ
  subst Ψ
  have hclosed (x : closedPoints X₁) : eC.hom x.val = (eX x).val := by
    have hx : N₁.placeOfPoint x = openSourcePlaceEquiv c₁ j₁ x :=
      congrArg (fun placeEquiv : closedPoints X₁ ≃ Place k K₁ => placeEquiv x) hplaces₁
    have hvx : v₀ (openSourcePlaceEquiv c₁ j₁ x) = openSourcePlaceEquiv c₂ j₂ (eX x) :=
      originalFirstPlaceEquiv_apply c₁ j₁ c₂ j₂ eX x
    have hpoint₂ :
        (N₂.placeEquiv.symm (v₀ (N₁.placeOfPoint x)) : closedPoints X₂) = eX x :=
      (congrArg (fun P => N₂.placeEquiv.symm (v₀ P)) hx).trans
        ((congrArg N₂.placeEquiv.symm hvx).trans
          ((congrArg (fun placeEquiv : closedPoints X₂ ≃ Place k K₂ =>
            placeEquiv.symm (openSourcePlaceEquiv c₂ j₂ (eX x))) hplaces₂).trans
            ((openSourcePlaceEquiv c₂ j₂).symm_apply_apply (eX x))))
    exact (hpoint x).trans (congrArg Subtype.val hpoint₂)
  have hcompact := CurveModel.genericSource_comp_iso_eq_of_functionFieldMap
    Φ N₁ N₂ eC hfield
  rw [CurveModel.ofGenericFieldSource_generic, CurveModel.ofGenericFieldSource_generic]
    at hcompact
  have hsource : p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂ := by
    apply (cancel_mono j₂).mp
    let compactHom : X₁ ⟶ X₂ := eC.hom
    let genericMap := Spec.map (CommRingCat.ofHom Φ.symm.toRingHom)
    have openSquare : u.hom ≫ j₂ = j₁ ≫ compactHom := hu
    have genericSquare : (p₁ ≫ j₁) ≫ compactHom = genericMap ≫ (p₂ ≫ j₂) := hcompact
    exact (Category.assoc p₁ u.hom j₂).trans
      ((congrArg (fun f : U₁ ⟶ X₂ => p₁ ≫ f) openSquare).trans
        ((Category.assoc p₁ j₁ compactHom).symm.trans
          (genericSquare.trans (Category.assoc genericMap p₂ j₂).symm)))
  exact ⟨Φ, ΦGeom, hΦGeombase, hstages, hord, τ, hτ, eC, u, heC, hclosed, hu, hsource⟩

omit [Fintype k] in
include hpSigma hpq in
/-- A direct affine-scheme endpoint for marked mixed reconstruction.
The isomorphism is semilinear over the reconstructed automorphism of the
finite constant field. Its inverse induces the displayed isomorphism of
coordinate rings, so this conclusion concerns the original affine schemes.
This is an interface to the reconstruction above, not a uniqueness or Hom theorem. -/
theorem finiteField_mixed_affine_isomorphism [Finite k]
    (marked : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (marking : ∀ z, arithmeticProjection sigma π₂ (marked z) =
      arithmeticProjection sigma π₁ z)
    (firstHyperbolic : 0 < 2 * (geometricGenus k c₁ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
    (secondHyperbolic : 0 < 2 * (geometricGenus k c₂ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))
    (threeBoundary : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁)) :
    ∃ (constantEquiv : k ≃+* k) (openIso : U₁ ≅ U₂)
      (coordinateEquiv : Γ(U₁, ⊤) ≃+* Γ(U₂, ⊤)),
      (openIso.hom ≫ (j₂ ≫ c₂) ≫
        Spec.map (CommRingCat.ofHom constantEquiv.toRingHom) = j₁ ≫ c₁) ∧
      coordinateEquiv.toRingHom = openIso.inv.appTop.hom := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨_, _, _, _, _, σ, _, compactIso, u, hv, _, hu, _⟩ :=
    exists_markedSchemeIso_with_constantStages k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
      sigma p hpSigma q hpq marked marking firstHyperbolic secondHyperbolic threeBoundary
  refine ⟨σ, u, (Scheme.Γ.mapIso u.symm.op).commRingCatIsoToRingEquiv, ?_, rfl⟩
  let s := Spec.map (CommRingCat.ofHom σ.toRingHom)
  change u.hom ≫ (j₂ ≫ c₂) ≫ s = j₁ ≫ c₁
  calc
    u.hom ≫ (j₂ ≫ c₂) ≫ s = (u.hom ≫ j₂) ≫ c₂ ≫ s := by
      simp only [Category.assoc]
    _ = (j₁ ≫ compactIso.hom) ≫ c₂ ≫ s :=
      congrArg (fun f : U₁ ⟶ X₂ => f ≫ c₂ ≫ s) hu
    _ = j₁ ≫ c₁ :=
      (Category.assoc j₁ compactIso.hom (c₂ ≫ s)).trans
        (congrArg (fun f : X₁ ⟶ Spec (.of k) => j₁ ≫ f) hv)

include hhyperbolic₁ hhyperbolic₂ hthree in
omit [Fintype k] [Fact (p : ℕ).Prime] [CharP k q] in
private theorem affineIso_of_allPrimesMixed [Finite k]
    (mixed : ArithmeticQuotient Set.univ (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient Set.univ (π₂).toMonoidHom.ker)
    (hmixed : ∀ z, arithmeticProjection Set.univ π₂ (mixed z) =
      arithmeticProjection Set.univ π₁ z) :
    ∃ (constantEquiv : k ≃+* k) (openIso : U₁ ≅ U₂)
      (coordinateEquiv : Γ(U₁, ⊤) ≃+* Γ(U₂, ⊤)),
      (openIso.hom ≫ (j₂ ≫ c₂) ≫
        Spec.map (CommRingCat.ofHom constantEquiv.toRingHom) = j₁ ≫ c₁) ∧
      coordinateEquiv.toRingHom = openIso.inv.appTop.hom := by
  let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨l, hlbound, hlprime⟩ := Nat.exists_infinite_primes (ringChar k + 1)
  let ell : ℕ+ := ⟨l, hlprime.pos⟩
  have : Fact (ell : ℕ).Prime := ⟨hlprime⟩
  have hell : (ell : ℕ) ≠ ringChar k :=
    ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self (ringChar k)) hlbound)
  exact finiteField_mixed_affine_isomorphism k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
    Set.univ ell (Set.mem_univ _) (ringChar k) hell mixed hmixed
    hhyperbolic₁ hhyperbolic₂ hthree

include hhyperbolic₁ hhyperbolic₂ hthree in
omit [Fintype k] [Fact (p : ℕ).Prime] [CharP k q] in
/-- Geometrically two-step arithmetic input reconstructs the original affine
schemes when the geometric boundary has at least three points. The input
preserves the original arithmetic projection; no lift to an isomorphism of
full fundamental groups is required. The scheme isomorphism is semilinear
over an automorphism of the finite field. -/
theorem finiteField_metabelian_affine_isomorphism [Finite k]
    (e₂ : ArithmeticMetabelianQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticMetabelianQuotient (π₂).toMonoidHom.ker)
    (he₂ : ∀ z, arithmeticMetabelianProjection π₂ (e₂ z) =
      arithmeticMetabelianProjection π₁ z) :
    ∃ (constantEquiv : k ≃+* k) (openIso : U₁ ≅ U₂)
      (coordinateEquiv : Γ(U₁, ⊤) ≃+* Γ(U₂, ⊤)),
      (openIso.hom ≫ (j₂ ≫ c₂) ≫
        Spec.map (CommRingCat.ofHom constantEquiv.toRingHom) = j₁ ≫ c₁) ∧
      coordinateEquiv.toRingHom = openIso.inv.appTop.hom := by
  let mixed := mixedEquivOfMetabelian Set.univ π₁ π₂ e₂ he₂
  have hmixed : ∀ z, arithmeticProjection Set.univ π₂ (mixed z) =
      arithmeticProjection Set.univ π₁ z :=
    mixedEquivOfMetabelian_over_base Set.univ π₁ π₂ e₂ he₂
  exact affineIso_of_allPrimesMixed k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
    hhyperbolic₁ hhyperbolic₂ hthree mixed hmixed

include hhyperbolic₁ hhyperbolic₂ hthree in
omit [Fintype k] [Fact (p : ℕ).Prime] [CharP k q] in
/-- The at-least-three-boundary case directly from the original marked
geometric three-step groups. The actual affine schemes and their coordinate
rings are reconstructed; no intermediate covering scheme is supplied. -/
theorem finiteField_threeStep_affine_isomorphism_of_three_boundary [Finite k]
    (e₃ : ArithmeticThreeStepQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticThreeStepQuotient (π₂).toMonoidHom.ker)
    (he₃ : ∀ z, arithmeticThreeStepProjection π₂ (e₃ z) =
      arithmeticThreeStepProjection π₁ z) :
    ∃ (constantEquiv : k ≃+* k) (openIso : U₁ ≅ U₂)
      (coordinateEquiv : Γ(U₁, ⊤) ≃+* Γ(U₂, ⊤)),
      (openIso.hom ≫ (j₂ ≫ c₂) ≫
        Spec.map (CommRingCat.ofHom constantEquiv.toRingHom) = j₁ ≫ c₁) ∧
      coordinateEquiv.toRingHom = openIso.inv.appTop.hom := by
  let mixed := mixedEquivOfThreeStep Set.univ π₁ π₂ e₃ he₃
  have hmixed : ∀ z, arithmeticProjection Set.univ π₂ (mixed z) =
      arithmeticProjection Set.univ π₁ z :=
    mixedEquivOfThreeStep_over_base Set.univ π₁ π₂ e₃ he₃
  exact affineIso_of_allPrimesMixed k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
    hhyperbolic₁ hhyperbolic₂ hthree mixed hmixed

end AnabelianGeometry.FiniteField
