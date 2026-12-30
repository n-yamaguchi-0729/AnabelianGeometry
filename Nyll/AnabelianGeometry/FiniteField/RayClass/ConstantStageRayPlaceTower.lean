/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageClosedBaseTower
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStagePointPlaceRestriction
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayPlacesCoordinates
public import Nyll.AnabelianGeometry.FiniteField.RayClass.NativeRayTransferSquare

/-!
# Restriction of the actual marked stage-place comparisons

Closed points cover all native places through the fixed point-place
equivalence. The proved finite-projection square therefore descends to
the original restriction square for the marked place maps.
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
local notation "eX[" n "]" => constantStageClosedBaseEquiv
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "v[" n "]" => constantStageRayPlaces
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The actual marked stage-place maps commute with every original finite restriction. -/
theorem constantStageRayPlaceEquiv_restrict_tower :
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
    ∀ (i l : I) (hil : i ≤ l) (w : Place k (native k Ω₁ c₁ j₁ l.degree).carrier),
    v[i.degree] (geometricArtinStagePlaceRestrict k K₁ Ω₁ i l hil w) =
      geometricArtinStagePlaceRestrict k K₂ Ω₂ (θ i) (θ l) ((θ).monotone hil)
        (v[l.degree] w) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra secondBaseAlgebra firstClosureAlgebra secondClosureAlgebra
    firstClosureTower secondClosureTower i l hil w
  let firstLower := pointPlaces k κ Ω₁ c₁ j₁ i.degree
  let firstUpper := pointPlaces k κ Ω₁ c₁ j₁ l.degree
  let secondLower := pointPlaces k κ Ω₂ c₂ j₂ i.degree
  let secondUpper := pointPlaces k κ Ω₂ c₂ j₂ l.degree
  let firstProjection := finiteSourceClosedPoint
    (constantStageCompactificationProjection k κ Ω₁ c₁ j₁ i l hil)
  let secondProjection := finiteSourceClosedPoint
    (constantStageCompactificationProjection k κ Ω₂ c₂ j₂
      (θ i) (θ l) ((θ).monotone hil))
  have firstRestriction := pointPlaces_restrict k κ Ω₁ c₁ j₁ i l hil
  have secondRestriction := pointPlaces_restrict k κ Ω₂ c₂ j₂
    (θ i) (θ l) ((θ).monotone hil)
  have pointSquare := constantStageClosedBaseEquiv_project_tower
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ i l hil
  have lowerComparison := constantStageRayPlaces_pointPlaces
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ i.degree sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
  have upperComparison := constantStageRayPlaces_pointPlaces
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ l.degree sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
  have descended := nativeRayTransferSquare_of_surjective
    firstUpper firstLower secondUpper secondLower firstProjection secondProjection
    eX[l.degree] eX[i.degree]
    (geometricArtinStagePlaceRestrict k K₁ Ω₁ i l hil)
    (geometricArtinStagePlaceRestrict k K₂ Ω₂ (θ i) (θ l) ((θ).monotone hil))
    v[l.degree] v[i.degree] firstUpper.surjective
    firstRestriction secondRestriction pointSquare upperComparison lowerComparison
  exact descended w

end AnabelianGeometry.FiniteField.ArithmeticSection
