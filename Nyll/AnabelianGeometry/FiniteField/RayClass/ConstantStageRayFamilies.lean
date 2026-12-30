/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayData
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayConstants
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayFunctionFieldData
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageComparison
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayComparison
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayPlaces
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.GeometricArtinKernel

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

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original place family, retaining its arbitrary stage-presentation inputs. -/
noncomputable def constantStageNativeRayPlaceEquivFamily
  [_firstPlacesStageRatFuncAlgebra :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    Algebra (RatFunc (constants k κ Ω₁ c₁ j₁ i.degree).carrier)
      (native k Ω₁ c₁ j₁ i.degree).carrier]
  [_firstPlacesStageRatFuncTower :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    IsScalarTower (constants k κ Ω₁ c₁ j₁ i.degree).carrier
      (RatFunc (constants k κ Ω₁ c₁ j₁ i.degree).carrier)
      (native k Ω₁ c₁ j₁ i.degree).carrier]
  [_firstPlacesStageFunctionField :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    FunctionField (constants k κ Ω₁ c₁ j₁ i.degree).carrier
      (native k Ω₁ c₁ j₁ i.degree).carrier]
  [_firstPlacesStagePrincipalDivisors :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    HasPrincipalDivisors (constants k κ Ω₁ c₁ j₁ i.degree).carrier
      (native k Ω₁ c₁ j₁ i.degree).carrier]
  [_secondPlacesStageRatFuncAlgebra :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    Algebra (RatFunc (constants k κ Ω₂ c₂ j₂ i.degree).carrier)
      (native k Ω₂ c₂ j₂ i.degree).carrier]
  [_secondPlacesStageRatFuncTower :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    IsScalarTower (constants k κ Ω₂ c₂ j₂ i.degree).carrier
      (RatFunc (constants k κ Ω₂ c₂ j₂ i.degree).carrier)
      (native k Ω₂ c₂ j₂ i.degree).carrier]
  [_secondPlacesStageFunctionField :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    FunctionField (constants k κ Ω₂ c₂ j₂ i.degree).carrier
      (native k Ω₂ c₂ j₂ i.degree).carrier]
  [_secondPlacesStagePrincipalDivisors :
    ∀ i : FunctionField.RayClass.GeometricArtinIndex k U₁.functionField Ω₁,
    HasPrincipalDivisors (constants k κ Ω₂ c₂ j₂ i.degree).carrier
      (native k Ω₂ c₂ j₂ i.degree).carrier]
    (i : I) : Places (S₁[i]) ≃ Places (S₂[i]) :=
  constantStageRayPlaces k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ i.degree
    sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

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
local notation "comparison[" i "]" => constantStageRayComparison
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ (FunctionField.RayClass.GeometricArtinIndex.degree i)
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ (D₁[i]) (D₂[i])

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The actual native ray isomorphisms, one concrete stage at a time. -/
noncomputable def constantStageNativeRayEquivFamily (i : I) :
    RayGroup (S₁[i]) ≃* RayGroup (S₂[i]) :=
  (comparison[i]).ray

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original degree compatibility of every actual native ray isomorphism. -/
theorem constantStageNativeRayDegreeFamily (i : I) :
    Degree (S₁[i]) (S₂[i])
      (constantStageNativeRayEquivFamily k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
        sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ i) :=
  (comparison[i]).degree

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original local Artin closures at every pair of corresponding stage places. -/
theorem constantStageNativeRayLocalClosureFamily (i : I) :
    LocalClosure (S₁[i]) (S₂[i])
      (constantStageNativeRayEquivFamily k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
        sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ i)
      (constantStageNativeRayPlaceEquivFamily k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
        sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ i) := by
  have supplied := (comparison[i]).localClosure
  exact supplied

end AnabelianGeometry.FiniteField.ArithmeticSection
