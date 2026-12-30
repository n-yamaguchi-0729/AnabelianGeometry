/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayBaseChange
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageComparison
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.GeometricNativeRayTransfer

/-!
# One native quotient in its original geometric-stage coordinates

This computation fixes a single stage's field and ray dictionaries before
using its quotient map in transition squares. The target equality uses
the original geometric-stage quotient as its explicit carrier.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve FunctionField FunctionField.RayClass LocalClassFieldTheory
open ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData

attribute [local instance] Data.field Data.baseAlgebra
  stageRatFuncAlgebra stageRatFuncTower stageFunctionField stagePrincipalDivisors
  GeometricallyIrreducible.geometricallyConnected
  constantStageBoundary_openGeometricallyIntegral

variable (k Ω : Type) [Field k] [Finite k] [Field Ω]
  {X U : Scheme} [IsIntegral X]
  [IsIntegral U]
  [Algebra U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]
  [originalRatFuncAlgebra : Algebra (RatFunc k) U.functionField]
  [originalRatFuncTower : let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField]
  [originalFunctionField : FunctionField k U.functionField]

local notation "K" => U.functionField
local notation "I" => GeometricArtinIndex k K Ω
local notation "S[" n "]" => native k Ω c j n

/-- The stored quotient is the literal original geometric-stage quotient map. -/
theorem quotient_native :
    let : Algebra k K := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K := originalRatFuncTower
    let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    let originalModulus : FunctionField.RayClass.Modulus k K := openSourceBoundaryModulus c j
    ∀ (i : I) (z : localAbsoluteAbelianProfinite (geometricArtinStageField k K Ω i)),
    @Eq (localAbsoluteAbelianProfinite (geometricArtinStageField k K Ω i) ⧸
        artinRaySubgroup (reindexAlongPlaces (geometricArtinStageField k K Ω i) originalModulus))
      (quotient S[i.degree] z)
      (QuotientGroup.mk'
        (artinRaySubgroup (reindexAlongPlaces (geometricArtinStageField k K Ω i) originalModulus))
        z) := by
  intro originalBaseAlgebra originalBaseTower originalClosureAlgebra originalClosureTower
    originalModulus i z
  rfl

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
