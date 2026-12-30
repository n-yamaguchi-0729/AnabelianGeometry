/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayOriginalTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayPlaceTower
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayPlaceConjugation
public import Nyll.AnabelianGeometry.FiniteField.RayClass.NativeRestrictedRayTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageRestrictedTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageFunctionConjugation
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.FieldIsomorphismReconstruction
public import Nyll.GaloisCohomology.Kummer.NativeSemilinearConjugation

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayConjugation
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
# The marked native ray maps at all constant stages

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
/-- Original subgroup transfer descends to the same fixed native ray presentations. -/
theorem constantStageRayEquiv_transfer :
    let : Algebra k K₁ := (j₁ ≫ c₁).functionFieldAlgebra
    let : Algebra k K₂ := (j₂ ≫ c₂).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K₁ := firstOriginalRatFuncTower
    let : IsScalarTower k (RatFunc k) K₂ := secondOriginalRatFuncTower
    let : Algebra k Ω₁ := ((algebraMap K₁ Ω₁).comp (algebraMap k K₁)).toAlgebra
    let : Algebra k Ω₂ := ((algebraMap K₂ Ω₂).comp (algebraMap k K₂)).toAlgebra
    let : IsScalarTower k K₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower k K₂ Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i l : I) (hil : i ≤ l),
    nativeRayTransferSquare
      (SourceLower := RayGroup (S₁[i])) (SourceUpper := RayGroup (S₁[l]))
      (TargetLower := RayGroup (S₂[i])) (TargetUpper := RayGroup (S₂[l]))
      (originalRayTransition k Ω₁ c₁ j₁ i l hil)
      (originalRayTransition k Ω₂ c₂ j₂
        (⟨i.degree⟩ : GeometricArtinIndex k K₂ Ω₂)
        (⟨l.degree⟩ : GeometricArtinIndex k K₂ Ω₂) ((θ).monotone hil))
      (γ[i]) (γ[l]) := by
  intro base₁ base₂ tower₁ tower₂ closure₁ closure₂ closureTower₁ closureTower₂ i l hil
  let : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
  let : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
  let : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
  let : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
  let T₁ := openNormalInclusionTransfer (H₁[l]) (H₁[i])
    (constantStagePreimage_antitone k κ Ω₁ (j₁ ≫ c₁) i l hil)
  let T₂ := openNormalInclusionTransfer (H₂[l]) (H₂[i])
    (constantStagePreimage_antitone k κ Ω₂ (j₂ ≫ c₂)
      (⟨i.degree⟩ : GeometricArtinIndex k K₂ Ω₂)
      (⟨l.degree⟩ : GeometricArtinIndex k K₂ Ω₂) ((θ).monotone hil))
  have surjective := source_surjective k κ Ω₁ c₁ j₁ i.degree (D₁[i])
  have firstSquare := source_transfer_original k κ Ω₁ c₁ j₁ i l hil (D₁[i]) (D₁[l])
  let targetTransition : RayGroup (S₂[i]) →ₜ* RayGroup (S₂[l]) :=
    originalRayTransition k Ω₂ c₂ j₂
      (⟨i.degree⟩ : GeometricArtinIndex k K₂ Ω₂) ⟨l.degree⟩ ((θ).monotone hil)
  have secondSquare := source_transfer_original_degree k κ Ω₂ c₂ j₂
    i.degree l.degree ((θ).monotone hil)
    (D₂[i]) (D₂[l])
  have arithmeticSquare := arithmeticPreimageCoverAbelianEquivOfFirst_inclusion_transfer
    π₁ π₂ firstMap firstMarking
    (constantDegreeOpenNormal k κ l.degree) (constantDegreeOpenNormal k κ i.degree)
    (constantDegreeOpenNormal_antitone k κ
      ((FunctionField.fullConstantDegreeStage_le_iff k K₁ Ω₁).mp hil))
  have lowerRepresentative := constantStageRayComparison_source
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ i.degree sigma p hpSigma q hpq e he
    hhyperbolic₁ hhyperbolic₂ (D₁[i]) (D₂[i])
  have upperRepresentative := constantStageRayComparison_source
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ l.degree sigma p hpSigma q hpq e he
    hhyperbolic₁ hhyperbolic₂ (D₁[l]) (D₂[l])
  intro x
  obtain ⟨a, rfl⟩ := surjective x
  calc
    (γ[l]) (originalRayTransition k Ω₁ c₁ j₁ i l hil ((B₁[i]) a)) =
        (γ[l]) ((B₁[l]) (T₁ a)) :=
      congrArg (fun y : RayGroup (S₁[l]) => (γ[l]) y) (firstSquare a).symm
    _ = (B₂[l]) ((α[l]) (T₁ a)) := upperRepresentative (T₁ a)
    _ = (B₂[l]) (T₂ ((α[i]) a)) :=
      congrArg (fun y => (B₂[l]) y) (arithmeticSquare a)
    _ = targetTransition ((B₂[i]) ((α[i]) a)) := secondSquare ((α[i]) a)
    _ = targetTransition ((γ[i]) ((B₁[i]) a)) :=
      congrArg (fun y : RayGroup (S₂[i]) => targetTransition y) (lowerRepresentative a).symm

local notation "v[" i "]" => constantStageNativeRayPlaceEquivFamily
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ i
local notation "closure[" i "]" => constantStageNativeRayLocalClosureFamily
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ i
local notation "degree[" i "]" => constantStageNativeRayDegreeFamily
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ i

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original reconstructed restricted products commute after their actual Artin maps. -/
theorem constantStageReconstructedRestrictedRayEquiv_transfer_artin :
    let : Algebra k K₁ := (j₁ ≫ c₁).functionFieldAlgebra
    let : Algebra k K₂ := (j₂ ≫ c₂).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K₁ := firstOriginalRatFuncTower
    let : IsScalarTower k (RatFunc k) K₂ := secondOriginalRatFuncTower
    let : Algebra k Ω₁ := ((algebraMap K₁ Ω₁).comp (algebraMap k K₁)).toAlgebra
    let : Algebra k Ω₂ := ((algebraMap K₂ Ω₂).comp (algebraMap k K₂)).toAlgebra
    let : IsScalarTower k K₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower k K₂ Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i l : I) (hil : i ≤ l),
    RestrictedTransferStatement (S₁[i]) (S₁[l]) (S₂[i]) (S₂[l])
      (v[i]) (v[l]) (γ[i]) (γ[l]) (closure[i]) (closure[l]) (degree[i]) (degree[l])
      (originalRestrictedRayTransition k Ω₁ c₁ j₁ i l hil)
      (originalRestrictedRayTransition k Ω₂ c₂ j₂
        (⟨i.degree⟩ : GeometricArtinIndex k K₂ Ω₂)
        (⟨l.degree⟩ : GeometricArtinIndex k K₂ Ω₂) ((θ).monotone hil)) := by
  intro base₁ base₂ tower₁ tower₂ closure₁ closure₂ closureTower₁ closureTower₂ i l hil
  let : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
  let : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
  let : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
  let : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
  refine restrictedTransfer_of_nativeSquare (S₁[i]) (S₁[l]) (S₂[i]) (S₂[l])
    (v[i]) (v[l]) (γ[i]) (γ[l]) (closure[i]) (closure[l]) (degree[i]) (degree[l])
    (originalRestrictedRayTransition k Ω₁ c₁ j₁ i l hil)
    (originalRestrictedRayTransition k Ω₂ c₂ j₂
      (⟨i.degree⟩ : GeometricArtinIndex k K₂ Ω₂)
      (⟨l.degree⟩ : GeometricArtinIndex k K₂ Ω₂) ((θ).monotone hil))
    (originalRayTransition k Ω₁ c₁ j₁ i l hil)
    (originalRayTransition k Ω₂ c₂ j₂
      (⟨i.degree⟩ : GeometricArtinIndex k K₂ Ω₂)
      (⟨l.degree⟩ : GeometricArtinIndex k K₂ Ω₂) ((θ).monotone hil))
    ?_ ?_ ?_
  · exact originalRayTransition_artin k Ω₁ c₁ j₁ i l hil
  · have reciprocity := originalRayTransition_artin_degree k Ω₂ c₂ j₂
      i.degree l.degree ((θ).monotone hil)
    dsimp (config := { instances := true }) only
      [base₂, tower₂, closure₂, closureTower₂, GeometricArtinIndex.degree] at reciprocity ⊢
    with_reducible exact reciprocity
  · exact constantStageRayEquiv_transfer
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ i l hil


end AnabelianGeometry.FiniteField.ArithmeticSection
