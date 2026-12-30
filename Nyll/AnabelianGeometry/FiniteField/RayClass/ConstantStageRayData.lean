/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayBaseChange
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayFunctionFieldData
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRaySource

/-!
# A fixed presentation of one actual constant stage

The actual stage carrier, its field and constant algebra, its native
presentation and its boundary are constructed together. No compatibility
of ray maps is an input to these data.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve FunctionField FunctionField.RayClass LocalClassFieldTheory
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData

/-- A field with its fixed native ray presentation and boundary. -/
structure Data (k : Type*) [Field k] where
  /-- The actual field carrier. -/
  carrier : Type*
  /-- Its original field structure. -/
  [field : Field carrier]
  /-- Its fixed original constant action. -/
  [baseAlgebra : Algebra k carrier]
  /-- Its original rational parameter and proved function-field properties. -/
  presentation : RayFunctionFieldData k carrier
  /-- The actual boundary modulus. -/
  modulus : FunctionField.RayClass.Modulus k carrier

attribute [local instance] Data.field Data.baseAlgebra

/-- The ray quotient formed using precisely the stored field data. -/
abbrev RayGroup {k : Type*} [Field k] [Finite k] (stage : Data k) : Type _ :=
  letI := stage.presentation.ratFuncAlgebra
  letI := stage.presentation.ratFuncTower
  letI := stage.presentation.functionField
  letI := stage.presentation.principalDivisors
  localAbsoluteAbelianProfinite stage.carrier ⧸ artinRaySubgroup stage.modulus

variable (k Ω : Type) [Field k] [Finite k] [Field Ω]
  {X U : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : U ⟶ X) [IsOpenImmersion j]
  [Algebra (RatFunc k) U.functionField]
  [originalTower : let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField]
  [FunctionField k U.functionField]

/-- Construct one actual constant stage from the original open curve.
All structures are the original canonical suppliers, fixed in dependency order. -/
noncomputable def native (n : ℕ) [NeZero n] : Data k := by
  letI : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
  letI : IsScalarTower k (RatFunc k) U.functionField := originalTower
  letI : Algebra k Ω :=
    ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
  letI : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let L := (fullConstantDegreeStage k U.functionField Ω n).toIntermediateField
  letI : IsScalarTower k U.functionField L := IntermediateField.isScalarTower L
  letI : FiniteDimensional U.functionField L :=
    (fullConstantDegreeStage k U.functionField Ω n).finiteDimensional
  let originalModulus : FunctionField.RayClass.Modulus k U.functionField :=
    openSourceBoundaryModulus c j
  exact
    { carrier := L
      field := inferInstance
      baseAlgebra := inferInstance
      presentation := RayFunctionFieldData.ofFiniteExtension k U.functionField L
      modulus := reindexAlongPlaces L originalModulus }

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
