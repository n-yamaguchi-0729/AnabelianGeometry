/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStagePointPlaceConjugation
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayPlacesCoordinates
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayConstruction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.GeometricArtinBoundaryStages
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Mathlib.Logic.Function.Basic

/-!
# Conjugation of the actual marked place comparison

Original first-cover points cover the native places through their centers.
Their proved center action for equal arithmetic labels and their literal
field-restriction law therefore give the same action on every native place.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve FunctionField FunctionField.RayClass
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

open ConstantStageRayData

attribute [local instance] Data.field Data.baseAlgebra
  GeometricallyIrreducible.geometricallyConnected
  constantStageBoundary_openGeometricallyIntegral
  ConstantPointStageGeometry.constantsSpecEtale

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

local notation "K₁" => U₁.functionField
local notation "K₂" => U₂.functionField
local notation "I" => GeometricArtinIndex k K₁ Ω₁
local notation "θ" => geometricArtinIndexOrderIso k K₁ Ω₁ k K₂ Ω₂
local notation "E₁" => geometricArtinStageField k K₁ Ω₁
local notation "E₂" => geometricArtinStageField k K₂ Ω₂
local notation "π₁" =>
  arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" =>
  arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) (U₂.genericExtensionMorphism Ω₂)
local notation "eX[" n "]" => constantStageClosedBaseEquiv
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "v[" n "]" => constantStageRayPlaces
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "F₀" => firstCoverClosedPointEquivOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Equal original arithmetic labels intertwine the actual field actions on stage places. -/
theorem constantStageRayPlaceEquiv_conjugation :
    let : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let : Algebra k K₁ := (j₁ ≫ c₁).functionFieldAlgebra
    let : Algebra k K₂ := (j₂ ≫ c₂).functionFieldAlgebra
    let : Algebra k Ω₁ := ((algebraMap K₁ Ω₁).comp (algebraMap k K₁)).toAlgebra
    let : Algebra k Ω₂ := ((algebraMap K₂ Ω₂).comp (algebraMap k K₂)).toAlgebra
    let : IsScalarTower k K₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower k K₂ Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i : I) (σ₁ : Gal(Ω₁/K₁)) (σ₂ : Gal(Ω₂/K₂))
      (_ : π₂ (fieldSourceAbsoluteGaloisHom K₂ Ω₂
          (U₂.fromSpecStalk (genericPoint U₂)) σ₂) =
        π₁ (fieldSourceAbsoluteGaloisHom K₁ Ω₁
          (U₁.fromSpecStalk (genericPoint U₁)) σ₁))
      (w : Place k (native k Ω₁ c₁ j₁ i.degree).carrier),
    v[i.degree] (fieldIsoPlaceRestrict ((σ₁.restrictNormal (E₁ i)).restrictScalars k) w) =
      fieldIsoPlaceRestrict ((σ₂.restrictNormal (E₂ (θ i))).restrictScalars k) (v[i.degree] w) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra secondBaseAlgebra firstClosureAlgebra secondClosureAlgebra
    firstClosureTower secondClosureTower i σ₁ σ₂ hlabel w
  let firstPlaces := pointPlaces k κ Ω₁ c₁ j₁ i.degree
  let secondPlaces := pointPlaces k κ Ω₂ c₂ j₂ i.degree
  let firstCenter := constantStageClosedPointOfOriginalFirst k κ Ω₁ c₁ j₁ i.degree
  let secondCenter := constantStageClosedPointOfOriginalFirst k κ Ω₂ c₂ j₂ i.degree
  let comparison := v[i.degree]
  let firstAction := fieldIsoPlaceRestrict ((σ₁.restrictNormal (E₁ i)).restrictScalars k)
  let secondAction := fieldIsoPlaceRestrict ((σ₂.restrictNormal (E₂ (θ i))).restrictScalars k)
  let g₁ := firstNormalizationGaloisMap Ω₁ π₁ σ₁⁻¹
  let g₂ := firstNormalizationGaloisMap Ω₂ π₂ σ₂⁻¹
  have hlabels : arithmeticFirstProjection π₂ g₂ = arithmeticFirstProjection π₁ g₁ := by
    change π₂ (absoluteGenericGaloisToFundamentalGroup U₂ Ω₂ σ₂⁻¹) =
      π₁ (absoluteGenericGaloisToFundamentalGroup U₁ Ω₁ σ₁⁻¹)
    have firstCoordinate := congrArg π₁ (DFunLike.congr_fun
      (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U₁ Ω₁) σ₁)
    have secondCoordinate := congrArg π₂ (DFunLike.congr_fun
      (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U₂ Ω₂) σ₂)
    have originalLabel := secondCoordinate.trans (hlabel.trans firstCoordinate.symm)
    have firstInverse := map_inv
      ((π₁).toMonoidHom.comp (absoluteGenericGaloisToFundamentalGroup U₁ Ω₁)) σ₁
    have secondInverse := map_inv
      ((π₂).toMonoidHom.comp (absoluteGenericGaloisToFundamentalGroup U₂ Ω₂)) σ₂
    exact secondInverse.trans ((congrArg Inv.inv originalLabel).trans firstInverse.symm)
  have representatives : Function.Surjective (fun x => firstPlaces (firstCenter x)) :=
    firstPlaces.surjective.comp
      (constantStageClosedPointOfOriginalFirst_surjective k κ Ω₁ c₁ j₁ i.degree)
  have onRepresentatives : ∀ x,
      comparison (firstAction (firstPlaces (firstCenter x))) =
        secondAction (comparison (firstPlaces (firstCenter x))) := by
    intro x
    have centerComparison : eX[i.degree] (firstCenter x) = secondCenter (F₀ x) := by
      have supplied := constantStageClosedBaseEquiv_base_originalFirstPoint
        k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ i.degree sigma p hpSigma q hpq e he
        hhyperbolic₁ hhyperbolic₂ x
      dsimp only [firstCenter, secondCenter, constantStageClosedPointOfOriginalFirst]
      with_reducible_and_instances exact supplied
    have centerAction := constantStageClosedBaseEquiv_smul_originalFirst
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ i.degree sigma p hpSigma q hpq e he
      hhyperbolic₁ hhyperbolic₂ g₁ g₂ hlabels x
    have firstFieldAction := pointPlaces_conjugation k κ Ω₁ c₁ j₁ i.degree σ₁ x
    have secondFieldAction := pointPlaces_conjugation k κ Ω₂ c₂ j₂ i.degree σ₂ (F₀ x)
    have originalCoordinate := constantStageRayPlaces_pointPlaces
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ i.degree sigma p hpSigma q hpq e he
      hhyperbolic₁ hhyperbolic₂ (firstCenter x)
    have actedCoordinate := constantStageRayPlaces_pointPlaces
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ i.degree sigma p hpSigma q hpq e he
      hhyperbolic₁ hhyperbolic₂ (firstCenter (g₁ • x))
    exact (congrArg comparison firstFieldAction).trans (actedCoordinate.trans
      ((congrArg secondPlaces centerAction).trans (secondFieldAction.symm.trans
        (congrArg secondAction
          ((congrArg secondPlaces centerComparison).symm.trans originalCoordinate.symm)))))
  have allPlaces : ∀ z, comparison (firstAction z) = secondAction (comparison z) :=
    representatives.forall.mpr onRepresentatives
  exact allPlaces w

end AnabelianGeometry.FiniteField.ArithmeticSection
