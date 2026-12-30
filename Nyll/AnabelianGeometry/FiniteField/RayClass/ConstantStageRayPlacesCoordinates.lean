/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayPlaces
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStagePointPlaces
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayConstruction
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantPointStageGeometry

/-!
# The marked place comparison on retained closed-point coordinates

The reconstructed place map sends each literal source place to the place
of the reconstructed closed point, with the original constants forgotten.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve FunctionField
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

open ConstantStageRayData

attribute [local instance] Data.field Data.baseAlgebra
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

local notation "E" =>
  FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n)

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The actual marked place map preserves the retained closed-point coordinates. -/
theorem constantStageRayPlaces_pointPlaces
    (y : closedPoints (constantBaseChangeCompactification k E c₁)) :
    constantStageRayPlaces k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
        sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
        (pointPlaces k κ Ω₁ c₁ j₁ n y) =
      pointPlaces k κ Ω₂ c₂ j₂ n
        (constantStageClosedBaseEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
          sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ y) := by
  have supplied := constantStageRayPlaceEquiv_apply
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ y
  dsimp (config := { zetaDelta := true, instances := true }) only
    [constantStageRayPlaces, pointPlaces, native, constants, Equiv.trans_apply] at supplied ⊢
  simp only [Place.constantFieldEquiv_symm_apply]
  with_reducible_and_instances exact supplied

end AnabelianGeometry.FiniteField.ArithmeticSection
