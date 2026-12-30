/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayComparison
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayCoordinates
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayReconstruction

/-!
# Arithmetic subgroup coordinates for the fixed marked comparison

The actual ray component of the stored comparison is induced by the
original first-quotient map on arithmetic covering subgroups. The proof
retains the same presentations on both sides of the existing coordinate law.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve FunctionField
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

open ConstantStageRayData

attribute [local instance] GeometricallyIrreducible.geometricallyConnected
  constantStageBoundary_openGeometricallyIntegral
  Data.field Data.baseAlgebra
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

variable (n : ℕ) [NeZero n]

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

local notation "S₁" => native k Ω₁ c₁ j₁ n
local notation "S₂" => native k Ω₂ c₂ j₂ n
local notation "C₁" => Constants.carrier (constants k κ Ω₁ c₁ j₁ n)
local notation "C₂" => Constants.carrier (constants k κ Ω₂ c₂ j₂ n)

local notation "π₁" =>
  arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" =>
  arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) (U₂.genericExtensionMorphism Ω₂)

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The stored comparison carries each original subgroup coordinate to its marked image. -/
theorem constantStageRayComparison_source
    (first : RayFunctionFieldData C₁ (Data.carrier S₁))
    (second : RayFunctionFieldData C₂ (Data.carrier S₂)) :
    let : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    ∀ a : TopologicalAbelianization
        (arithmeticPreimageCover π₁ (constantDegreeOpenNormal k κ n)).toSubgroup,
    (constantStageRayComparison k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
        sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ first second).ray
        (source k κ Ω₁ c₁ j₁ n first a) =
      source k κ Ω₂ c₂ j₂ n second
        (arithmeticPreimageCoverAbelianEquivOfFirst π₁ π₂
          (firstEquivOfMarked sigma π₁ π₂ e he)
          (firstEquivOfMarked_over_base sigma π₁ π₂ e he)
          (constantDegreeOpenNormal k κ n) a) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian a
  let : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
  let : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
  let : IsScalarTower k (RatFunc k) U₁.functionField := firstOriginalRatFuncTower
  let : IsScalarTower k (RatFunc k) U₂.functionField := secondOriginalRatFuncTower
  let : Algebra k Ω₁ :=
    ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
  let : Algebra k Ω₂ :=
    ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
  let : IsScalarTower k U₁.functionField Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k U₂.functionField Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
  let F₁ := (fullConstantDegreeStage k U₁.functionField Ω₁ n).toIntermediateField
  let F₂ := (fullConstantDegreeStage k U₂.functionField Ω₂ n).toIntermediateField
  let E := (finiteConstantsInClosure k κ n).toIntermediateField
  let : IsScalarTower k U₁.functionField F₁ := IntermediateField.isScalarTower F₁
  let : IsScalarTower k U₂.functionField F₂ := IntermediateField.isScalarTower F₂
  let : FiniteDimensional U₁.functionField F₁ :=
    (fullConstantDegreeStage k U₁.functionField Ω₁ n).finiteDimensional
  let : FiniteDimensional U₂.functionField F₂ :=
    (fullConstantDegreeStage k U₂.functionField Ω₂ n).finiteDimensional
  let : Algebra E F₁ := constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
  let : Algebra E F₂ := constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
  let : IsScalarTower k E F₁ := constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
  let : IsScalarTower k E F₂ := constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
  let : Algebra (RatFunc k) F₁ := (S₁).presentation.ratFuncAlgebra
  let : IsScalarTower k (RatFunc k) F₁ := (S₁).presentation.ratFuncTower
  let : FunctionField k F₁ := (S₁).presentation.functionField
  let : HasPrincipalDivisors k F₁ := (S₁).presentation.principalDivisors
  let : Algebra (RatFunc k) F₂ := (S₂).presentation.ratFuncAlgebra
  let : IsScalarTower k (RatFunc k) F₂ := (S₂).presentation.ratFuncTower
  let : FunctionField k F₂ := (S₂).presentation.functionField
  let : HasPrincipalDivisors k F₂ := (S₂).presentation.principalDivisors
  let : Algebra (RatFunc E) F₁ := first.ratFuncAlgebra
  let : IsScalarTower E (RatFunc E) F₁ := first.ratFuncTower
  let : FunctionField E F₁ := first.functionField
  let : HasPrincipalDivisors E F₁ := first.principalDivisors
  let : Algebra (RatFunc E) F₂ := second.ratFuncAlgebra
  let : IsScalarTower E (RatFunc E) F₂ := second.ratFuncTower
  let : FunctionField E F₂ := second.functionField
  let : HasPrincipalDivisors E F₂ := second.principalDivisors
  have supplied := constantStageRayEquiv_abelian
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ a
  dsimp (config := { zetaDelta := true, instances := true }) only
    [constantStageRayComparison, source, RayGroup, native] at supplied ⊢
  with_reducible_and_instances exact supplied

end AnabelianGeometry.FiniteField.ArithmeticSection
