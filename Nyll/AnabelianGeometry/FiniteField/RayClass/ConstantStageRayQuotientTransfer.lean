/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayQuotientComputation
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.GeometricNativeRayTransfer

/-!
# The actual transfer on fixed-stage quotient representatives

This is the original native quotient computation expressed with the
stored stage fields. It fixes the type-conversion boundary independently
of subgroup coordinates or their constant-field presentations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve FunctionField FunctionField.RayClass LocalClassFieldTheory
open ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData

attribute [local instance] Data.field Data.baseAlgebra
  GeometricallyIrreducible.geometricallyConnected
  constantStageBoundary_openGeometricallyIntegral

variable (k Ω : Type) [Field k] [Finite k] [Field Ω]
  {X U : Scheme} [IsIntegral X] [IsIntegral U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]
  [originalRatFuncAlgebra : Algebra (RatFunc k) U.functionField]
  [originalRatFuncTower : let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField]
  [originalFunctionField : FunctionField k U.functionField]

local notation "K" => U.functionField
local notation "I" => GeometricArtinIndex k K Ω
local notation "S[" n "]" => native k Ω c j n

/-- Original native transfer preserves the literal quotient representatives. -/
theorem quotient_transfer :
    let : Algebra k K := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K := originalRatFuncTower
    let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    let originalModulus : FunctionField.RayClass.Modulus k K := openSourceBoundaryModulus c j
    ∀ (i l : I) (hil : i ≤ l) (z : Absolute S[i.degree]),
    quotient S[l.degree] (geometricNativeAbsoluteTransition k K Ω i l hil z) =
      geometricNativeRayTransition k K Ω originalModulus
        (openSourceBoundaryModulus_le_one c j) i l hil (quotient S[i.degree] z) := by
  intro originalBaseAlgebra originalBaseTower originalClosureAlgebra originalClosureTower
    originalModulus i l hil z
  have lower := quotient_native k Ω c j i z
  have upper := quotient_native k Ω c j l
    (geometricNativeAbsoluteTransition k K Ω i l hil z)
  have supplied := geometricNativeRayTransition_mk k K Ω originalModulus
    (openSourceBoundaryModulus_le_one c j) i l hil z
  exact upper.trans (supplied.symm.trans
    (congrArg (geometricNativeRayTransition k K Ω originalModulus
      (openSourceBoundaryModulus_le_one c j) i l hil) lower.symm))

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
