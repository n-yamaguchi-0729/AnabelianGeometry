/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayTower
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayPlaceTower
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayPlaceConjugation
public import Nyll.AnabelianGeometry.FiniteField.RayClass.NativeRestrictedRayTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageRestrictedTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageFunctionConjugation
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.FieldIsomorphismReconstruction
public import Nyll.GaloisCohomology.Kummer.NativeSemilinearConjugation

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayFamilies
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayComparison
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayPlaces
public import Nyll.AnabelianGeometry.FiniteField.RayClass.NativeRayTransferSquare
public import Nyll.AnabelianGeometry.FiniteField.RayClass.NativeRayCompatibilityStatements
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.GeometricArtinKernel

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayCoordinateConjugation
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayComparisonCoordinates
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.GeometricArtinBoundaryStages
public import Nyll.ProCGroups.Abelian.FirstCoverConjugationCovariance
public import Nyll.ProCGroups.Abelian.FirstCoverTowerCovariance

/-!
# Native ray and reconstructed-function conjugation at constant stages

Each stage reuses its constructed field data and its original single-degree
marked comparison. The public families retain the original constant-field
presentation inputs.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve FunctionField
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

open ConstantStageRayData FunctionField.RayClass

attribute [local instance] Data.field Data.baseAlgebra
  Constants.field Constants.finite Constants.baseAlgebra Constants.finiteDimensional
  Constants.stageAlgebra Constants.tower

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

variable [firstOriginalRatFuncAlgebra : Algebra (RatFunc k) U₁.functionField]
  [firstOriginalRatFuncTower : let _ : Algebra k U₁.functionField :=
      (j₁ ≫ c₁).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₁.functionField]
  [firstOriginalFunctionField : FunctionField k U₁.functionField]
  [secondOriginalRatFuncAlgebra : Algebra (RatFunc k) U₂.functionField]
  [secondOriginalRatFuncTower : let _ : Algebra k U₂.functionField :=
      (j₂ ≫ c₂).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₂.functionField]
  [secondOriginalFunctionField : FunctionField k U₂.functionField]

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
  (hhyperbolic₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

local notation "I" => FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁
local notation "S₁[" i "]" => native k Ω₁ c₁ j₁
  (FunctionField.RayClass.GeometricArtinIndex.degree i)
local notation "S₂[" i "]" => native k Ω₂ c₂ j₂
  (FunctionField.RayClass.GeometricArtinIndex.degree i)

variable [firstStageRatFuncAlgebra :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    Algebra (RatFunc (constants k κ Ω₁ c₁ j₁ i.degree).carrier)
      (native k Ω₁ c₁ j₁ i.degree).carrier]
  [firstStageRatFuncTower :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    IsScalarTower (constants k κ Ω₁ c₁ j₁ i.degree).carrier
      (RatFunc (constants k κ Ω₁ c₁ j₁ i.degree).carrier)
      (native k Ω₁ c₁ j₁ i.degree).carrier]
  [firstStageFunctionField :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    FunctionField (constants k κ Ω₁ c₁ j₁ i.degree).carrier
      (native k Ω₁ c₁ j₁ i.degree).carrier]
  [firstStagePrincipalDivisors :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    HasPrincipalDivisors (constants k κ Ω₁ c₁ j₁ i.degree).carrier
      (native k Ω₁ c₁ j₁ i.degree).carrier]

variable [secondStageRatFuncAlgebra :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    Algebra (RatFunc (constants k κ Ω₂ c₂ j₂ i.degree).carrier)
      (native k Ω₂ c₂ j₂ i.degree).carrier]
  [secondStageRatFuncTower :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    IsScalarTower (constants k κ Ω₂ c₂ j₂ i.degree).carrier
      (RatFunc (constants k κ Ω₂ c₂ j₂ i.degree).carrier)
      (native k Ω₂ c₂ j₂ i.degree).carrier]
  [secondStageFunctionField :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    FunctionField (constants k κ Ω₂ c₂ j₂ i.degree).carrier
      (native k Ω₂ c₂ j₂ i.degree).carrier]
  [secondStagePrincipalDivisors :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    HasPrincipalDivisors (constants k κ Ω₂ c₂ j₂ i.degree).carrier
      (native k Ω₂ c₂ j₂ i.degree).carrier]

local notation "D₁[" i "]" => RayFunctionFieldData.ofInstances
  (Constants.carrier (constants k κ Ω₁ c₁ j₁
    (FunctionField.RayClass.GeometricArtinIndex.degree i)))
  (Data.carrier (S₁[i]))
local notation "D₂[" i "]" => RayFunctionFieldData.ofInstances
  (Constants.carrier (constants k κ Ω₂ c₂ j₂
    (FunctionField.RayClass.GeometricArtinIndex.degree i)))
  (Data.carrier (S₂[i]))
local notation "K₁" => U₁.functionField
local notation "K₂" => U₂.functionField
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)
local notation "H₁[" i "]" => arithmeticPreimageCover π₁
  (constantDegreeOpenNormal k κ (FunctionField.RayClass.GeometricArtinIndex.degree i))
local notation "H₂[" i "]" => arithmeticPreimageCover π₂
  (constantDegreeOpenNormal k κ (FunctionField.RayClass.GeometricArtinIndex.degree i))
local notation "θ" => FunctionField.RayClass.geometricArtinIndexOrderIso k K₁ Ω₁ k K₂ Ω₂
local notation "firstMap" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "firstMarking" => firstEquivOfMarked_over_base sigma π₁ π₂ e he
local notation "α[" i "]" => arithmeticPreimageCoverAbelianEquivOfFirst
  π₁ π₂ firstMap firstMarking
  (constantDegreeOpenNormal k κ (FunctionField.RayClass.GeometricArtinIndex.degree i))
local notation "B₁[" i "]" => source k κ Ω₁ c₁ j₁
  (FunctionField.RayClass.GeometricArtinIndex.degree i) (D₁[i])
local notation "B₂[" i "]" => source k κ Ω₂ c₂ j₂
  (FunctionField.RayClass.GeometricArtinIndex.degree i) (D₂[i])
local notation "γ[" i "]" => constantStageNativeRayEquivFamily
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ i

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Equal original arithmetic labels give the same native ray conjugation square. -/
theorem constantStageRayEquiv_conjugation :
    let _ : Algebra k K₁ := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k K₂ := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : IsScalarTower k (RatFunc k) K₁ := firstOriginalRatFuncTower
    let _ : IsScalarTower k (RatFunc k) K₂ := secondOriginalRatFuncTower
    let _ : Algebra k Ω₁ := ((algebraMap K₁ Ω₁).comp (algebraMap k K₁)).toAlgebra
    let _ : Algebra k Ω₂ := ((algebraMap K₂ Ω₂).comp (algebraMap k K₂)).toAlgebra
    let _ : IsScalarTower k K₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower k K₂ Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    let m₁ : FunctionField.RayClass.Modulus k K₁ := openSourceBoundaryModulus c₁ j₁
    let m₂ : FunctionField.RayClass.Modulus k K₂ := openSourceBoundaryModulus c₂ j₂
    ∀ (i : I) (σ₁ : Gal(Ω₁/K₁)) (σ₂ : Gal(Ω₂/K₂)),
    π₂ (fieldSourceAbsoluteGaloisHom K₂ Ω₂ (U₂.fromSpecStalk (genericPoint U₂)) σ₂) =
      π₁ (fieldSourceAbsoluteGaloisHom K₁ Ω₁ (U₁.fromSpecStalk (genericPoint U₁)) σ₁) →
    nativeRayTransferSquare
      (FunctionField.RayClass.geometricNativeRayConjugation k K₁ Ω₁ m₁
        (openSourceBoundaryModulus_le_one c₁ j₁) i σ₁)
      (FunctionField.RayClass.geometricNativeRayConjugation k K₂ Ω₂ m₂
        (openSourceBoundaryModulus_le_one c₂ j₂) (θ i) σ₂)
      (γ[i]) (γ[i]) := by
  intro base₁ base₂ tower₁ tower₂ closure₁ closure₂ closureTower₁ closureTower₂ m₁ m₂
    i σ₁ σ₂ hlabel
  let : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
  let : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
  let : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
  let : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
  let g₁ := fieldSourceAbsoluteGaloisHom K₁ Ω₁ (U₁.fromSpecStalk (genericPoint U₁)) σ₁
  let g₂ := fieldSourceAbsoluteGaloisHom K₂ Ω₂ (U₂.fromSpecStalk (genericPoint U₂)) σ₂
  let G₁ := TopologicalAbelianization.congr
    (ProCGroups.Subgroup.conjNormalContinuousMulEquiv (H₁[i]).toSubgroup g₁)
  let G₂ := TopologicalAbelianization.congr
    (ProCGroups.Subgroup.conjNormalContinuousMulEquiv (H₂[i]).toSubgroup g₂)
  let δ₁ := FunctionField.RayClass.geometricNativeRayConjugation k K₁ Ω₁ m₁
    (openSourceBoundaryModulus_le_one c₁ j₁) i σ₁
  let δ₂ := FunctionField.RayClass.geometricNativeRayConjugation k K₂ Ω₂ m₂
    (openSourceBoundaryModulus_le_one c₂ j₂) (θ i) σ₂
  have surjective := source_surjective k κ Ω₁ c₁ j₁ i.degree (D₁[i])
  have firstSquare := source_conjugation k κ Ω₁ c₁ j₁ i (D₁[i]) σ₁
  have secondSquare := source_conjugation k κ Ω₂ c₂ j₂ (θ i) (D₂[i]) σ₂
  have arithmeticSquare := arithmeticPreimageCoverAbelianEquivOfFirst_conjugation
    π₁ π₂ firstMap firstMarking (constantDegreeOpenNormal k κ i.degree) g₁ g₂ hlabel
  have representative := constantStageRayComparison_source
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ i.degree sigma p hpSigma q hpq e he
    hhyperbolic₁ hhyperbolic₂ (D₁[i]) (D₂[i])
  exact nativeRayTransferSquare_of_surjective
    (B₁[i]) (B₁[i]) (B₂[i]) (B₂[i]) G₁ G₂ (α[i]) (α[i]) δ₁ δ₂ (γ[i]) (γ[i])
    surjective firstSquare secondSquare arithmeticSquare representative representative

local notation "v[" i "]" => constantStageNativeRayPlaceEquivFamily
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ i
local notation "closure[" i "]" => constantStageNativeRayLocalClosureFamily
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ i
local notation "degree[" i "]" => constantStageNativeRayDegreeFamily
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ i

local notation "L₁[" i "]" => geometricArtinStageField k K₁ Ω₁ i
local notation "L₂[" i "]" => geometricArtinStageField k K₂ Ω₂ (θ i)

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Equal original arithmetic labels conjugate the same reconstructed native-stage function. -/
theorem constantStageReconstructedFunction_conjugation :
    let : Algebra k K₁ := (j₁ ≫ c₁).functionFieldAlgebra
    let : Algebra k K₂ := (j₂ ≫ c₂).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K₁ := firstOriginalRatFuncTower
    let : IsScalarTower k (RatFunc k) K₂ := secondOriginalRatFuncTower
    let : Algebra k Ω₁ := ((algebraMap K₁ Ω₁).comp (algebraMap k K₁)).toAlgebra
    let : Algebra k Ω₂ := ((algebraMap K₂ Ω₂).comp (algebraMap k K₂)).toAlgebra
    let : IsScalarTower k K₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower k K₂ Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    let sameLabel : Gal(Ω₁/K₁) → Gal(Ω₂/K₂) → Prop := fun σ₁ σ₂ =>
      π₂ (fieldSourceAbsoluteGaloisHom K₂ Ω₂ (U₂.fromSpecStalk (genericPoint U₂)) σ₂) =
        π₁ (fieldSourceAbsoluteGaloisHom K₁ Ω₁ (U₁.fromSpecStalk (genericPoint U₁)) σ₁)
    ∀ i : I,
    FunctionConjugationStatement (S₁[i]) (S₂[i]) (v[i]) (γ[i]) (closure[i]) (degree[i])
      (finiteGaloisStageAction (L₁[i])) (finiteGaloisStageAction (L₂[i])) sameLabel := by
  intro base₁ base₂ tower₁ tower₂ closure₁ closure₂ closureTower₁ closureTower₂ sameLabel i
  let : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
  let : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
  let : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
  let : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
  let sourceModulus₁ : FunctionField.RayClass.Modulus k K₁ :=
    openSourceBoundaryModulus c₁ j₁
  let sourceModulus₂ : FunctionField.RayClass.Modulus k K₂ :=
    openSourceBoundaryModulus c₂ j₂
  let action₁ (σ : Gal(Ω₁/K₁)) : (S₁[i]).carrier ≃ₐ[k] (S₁[i]).carrier :=
    (σ.restrictNormal (L₁[i])).restrictScalars k
  let action₂ (σ : Gal(Ω₂/K₂)) : (S₂[i]).carrier ≃ₐ[k] (S₂[i]).carrier :=
    (σ.restrictNormal (L₂[i])).restrictScalars k
  let ε₁ := geometricNativeStageClosureEquiv k K₁ Ω₁ i
  let ε₂ := geometricNativeStageClosureEquiv k K₂ Ω₂ (θ i)
  let ambient₁ (σ : Gal(Ω₁/K₁)) := KummerTheory.nativeSemilinearClosureEquiv ε₁ σ.toRingEquiv
  let ambient₂ (σ : Gal(Ω₂/K₂)) := KummerTheory.nativeSemilinearClosureEquiv ε₂ σ.toRingEquiv
  have lift₁ (σ : Gal(Ω₁/K₁)) := KummerTheory.nativeSemilinearClosureEquiv_algebraMap ε₁
    (σ.restrictNormal (L₁[i])).toRingEquiv σ.toRingEquiv
    (fun x => (AlgEquiv.restrictNormal_commutes σ (L₁[i]) x).symm)
  have lift₂ (σ : Gal(Ω₂/K₂)) := KummerTheory.nativeSemilinearClosureEquiv_algebraMap ε₂
    (σ.restrictNormal (L₂[i])).toRingEquiv σ.toRingEquiv
    (fun x => (AlgEquiv.restrictNormal_commutes σ (L₂[i]) x).symm)
  have reduced₁ : ∀ w : Places (S₁[i]), (S₁[i]).modulus w ≤ 1 :=
    reindexAlongPlaces_reduced (L := (L₁[i]).toIntermediateField)
      sourceModulus₁ (openSourceBoundaryModulus_le_one c₁ j₁)
  have reduced₂ : ∀ w : Places (S₂[i]), (S₂[i]).modulus w ≤ 1 :=
    reindexAlongPlaces_reduced (L := (L₂[i]).toIntermediateField)
      sourceModulus₂ (openSourceBoundaryModulus_le_one c₂ j₂)
  have invariant₁ (σ : Gal(Ω₁/K₁)) :
      fieldIsoRayModulus (action₁ σ) (S₁[i]).modulus = (S₁[i]).modulus :=
    fieldIsoRayModulus_baseChange_of_fixed (σ.restrictNormal (L₁[i]))
      sourceModulus₁
  have invariant₂ (σ : Gal(Ω₂/K₂)) :
      fieldIsoRayModulus (action₂ σ) (S₂[i]).modulus = (S₂[i]).modulus :=
    fieldIsoRayModulus_baseChange_of_fixed (σ.restrictNormal (L₂[i]))
      sourceModulus₂
  have supplied := functionConjugation_of_nativeSquare
    (S₁[i]) (S₂[i]) (v[i]) (γ[i]) (closure[i]) (degree[i])
    action₁ action₂ ambient₁ ambient₂ lift₁ lift₂ reduced₁ reduced₂ invariant₁ invariant₂ sameLabel
  apply supplied
  · intro σ₁ σ₂ hlabel w
    exact (constantStageRayPlaceEquiv_conjugation
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
      i σ₁ σ₂ hlabel w).symm
  · intro σ₁ σ₂ hlabel g
    exact constantStageRayEquiv_conjugation
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
      i σ₁ σ₂ hlabel g

end AnabelianGeometry.FiniteField.ArithmeticSection
