/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayConstruction
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStagePointTower
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantPointStageGeometry
public import Nyll.AnabelianGeometry.FiniteField.RayClass.NativeRayTransferSquare
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.GeometricArtinBoundaryStages

/-!
# Closed-point comparison along the actual constant tower

The centers of the same original first-cover point supply both closed-point
comparisons and both finite projections. Their proved coordinate laws descend
through the surjective upper-stage center map.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve FunctionField FunctionField.RayClass
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] GeometricallyIrreducible.geometricallyConnected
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
local notation "C[" n "]" =>
  FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n)
local notation "Y₁[" n "]" => constantBaseChangeCompactification k C[n] c₁
local notation "eX[" n "]" => constantStageClosedBaseEquiv
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "F₀" => firstCoverClosedPointEquivOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original closed-point comparisons commute with the actual finite stage projections. -/
theorem constantStageClosedBaseEquiv_project_tower :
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
    ∀ (i l : I) (hil : i ≤ l) (y : closedPoints Y₁[l.degree]),
    eX[i.degree]
        (finiteSourceClosedPoint (constantStageCompactificationProjection k κ Ω₁ c₁ j₁ i l hil) y) =
      finiteSourceClosedPoint
        (constantStageCompactificationProjection k κ Ω₂ c₂ j₂
          (θ i) (θ l) ((θ).monotone hil)) (eX[l.degree] y) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra secondBaseAlgebra firstClosureAlgebra secondClosureAlgebra
    firstClosureTower secondClosureTower i l hil y
  let firstLower := constantStageClosedPointOfOriginalFirst k κ Ω₁ c₁ j₁ i.degree
  let firstUpper := constantStageClosedPointOfOriginalFirst k κ Ω₁ c₁ j₁ l.degree
  let secondLower := constantStageClosedPointOfOriginalFirst k κ Ω₂ c₂ j₂ i.degree
  let secondUpper := constantStageClosedPointOfOriginalFirst k κ Ω₂ c₂ j₂ l.degree
  let firstProjection := finiteSourceClosedPoint
    (constantStageCompactificationProjection k κ Ω₁ c₁ j₁ i l hil)
  let secondProjection := finiteSourceClosedPoint
    (constantStageCompactificationProjection k κ Ω₂ c₂ j₂
      (θ i) (θ l) ((θ).monotone hil))
  have lowerComparison : ∀ x, eX[i.degree] (firstLower x) = secondLower (F₀ x) := by
    intro x
    have supplied := constantStageClosedBaseEquiv_base_originalFirstPoint
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ i.degree sigma p hpSigma q hpq e he
      hhyperbolic₁ hhyperbolic₂ x
    dsimp only [firstLower, secondLower, constantStageClosedPointOfOriginalFirst]
    with_reducible_and_instances exact supplied
  have upperComparison : ∀ x, eX[l.degree] (firstUpper x) = secondUpper (F₀ x) := by
    intro x
    have supplied := constantStageClosedBaseEquiv_base_originalFirstPoint
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ l.degree sigma p hpSigma q hpq e he
      hhyperbolic₁ hhyperbolic₂ x
    dsimp only [firstUpper, secondUpper, constantStageClosedPointOfOriginalFirst]
    with_reducible_and_instances exact supplied
  have firstCenters := constantStageClosedPointOfOriginalFirst_project k κ Ω₁ c₁ j₁ i l hil
  have secondCenters := constantStageClosedPointOfOriginalFirst_project k κ Ω₂ c₂ j₂
    (θ i) (θ l) ((θ).monotone hil)
  have surjective :=
    constantStageClosedPointOfOriginalFirst_surjective k κ Ω₁ c₁ j₁ l.degree
  have descended := nativeRayTransferSquare_of_surjective
    firstUpper firstLower secondUpper secondLower id id F₀ F₀
    firstProjection secondProjection eX[l.degree] eX[i.degree]
    surjective (fun x => (firstCenters x).symm) (fun x => (secondCenters x).symm)
    (fun _ => rfl) upperComparison lowerComparison
  exact descended y

end AnabelianGeometry.FiniteField.ArithmeticSection
