/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageComparison
public import Nyll.AnabelianGeometry.FiniteField.RayClass.NativeRestrictedRayTransfer

/-!
# Restricted Artin squares with fixed stage presentations

The four stage records supply their original dictionaries explicitly to
the ordinary-field Artin square. Its good-boundary conditions and all
maps are retained unchanged.
-/

@[expose] public section

open AlgebraicCurve FunctionField FunctionField.RayClass LocalClassFieldTheory

namespace AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData

attribute [local instance] Data.field Data.baseAlgebra

/-- The actual restricted product for the stored field and boundary. -/
abbrev RestrictedProduct {k : Type*} [Field k] (stage : Data k) : Type _ :=
  @RayRestrictedProduct k stage.carrier _ stage.field stage.baseAlgebra stage.modulus

/-- The original Artin homomorphism with the stored presentation. -/
noncomputable def artin {k : Type*} [Field k] [Finite k] (stage : Data k) :
    RestrictedProduct stage →* RayGroup stage :=
  letI := stage.field
  letI := stage.baseAlgebra
  letI := stage.presentation.ratFuncAlgebra
  letI := stage.presentation.ratFuncTower
  letI := stage.presentation.functionField
  letI := stage.presentation.principalDivisors
  restrictedProductAbsoluteArtin stage.modulus

variable {k : Type} [Field k] [Finite k]
  (sourceLower sourceUpper targetLower targetUpper : Data.{0, 0} k)
  (lowerPlaces : Places sourceLower ≃ Places targetLower)
  (upperPlaces : Places sourceUpper ≃ Places targetUpper)
  (lowerRay : RayGroup sourceLower ≃* RayGroup targetLower)
  (upperRay : RayGroup sourceUpper ≃* RayGroup targetUpper)
  (lowerClosure : LocalClosure sourceLower targetLower lowerRay lowerPlaces)
  (upperClosure : LocalClosure sourceUpper targetUpper upperRay upperPlaces)
  (lowerDegree : Degree sourceLower targetLower lowerRay)
  (upperDegree : Degree sourceUpper targetUpper upperRay)
  (sourceTransfer : RestrictedProduct sourceLower →* RestrictedProduct sourceUpper)
  (targetTransfer : RestrictedProduct targetLower →* RestrictedProduct targetUpper)

/-- The original good-boundary Artin square on the four actual stage presentations. -/
def RestrictedTransferStatement : Prop :=
  @nativeRestrictedRayTransferStatement k
    sourceLower.carrier sourceUpper.carrier targetLower.carrier targetUpper.carrier _ _
    sourceLower.field sourceLower.baseAlgebra sourceLower.presentation.ratFuncAlgebra
    sourceLower.presentation.ratFuncTower sourceLower.presentation.functionField
    sourceLower.presentation.principalDivisors
    sourceUpper.field sourceUpper.baseAlgebra sourceUpper.presentation.ratFuncAlgebra
    sourceUpper.presentation.ratFuncTower sourceUpper.presentation.functionField
    sourceUpper.presentation.principalDivisors
    targetLower.field targetLower.baseAlgebra targetLower.presentation.ratFuncAlgebra
    targetLower.presentation.ratFuncTower targetLower.presentation.functionField
    targetLower.presentation.principalDivisors
    targetUpper.field targetUpper.baseAlgebra targetUpper.presentation.ratFuncAlgebra
    targetUpper.presentation.ratFuncTower targetUpper.presentation.functionField
    targetUpper.presentation.principalDivisors
    sourceLower.modulus sourceUpper.modulus targetLower.modulus targetUpper.modulus
    lowerPlaces upperPlaces lowerRay upperRay lowerClosure upperClosure lowerDegree upperDegree
    sourceTransfer targetTransfer

/-- The actual native square and the actual Artin transfer formulas give the restricted square. -/
theorem restrictedTransfer_of_nativeSquare
    (sourceRayTransfer : RayGroup sourceLower → RayGroup sourceUpper)
    (targetRayTransfer : RayGroup targetLower → RayGroup targetUpper)
    (sourceArtin : ∀ a, artin sourceUpper (sourceTransfer a) =
      sourceRayTransfer (artin sourceLower a))
    (targetArtin : ∀ a, artin targetUpper (targetTransfer a) =
      targetRayTransfer (artin targetLower a))
    (nativeSquare : nativeRayTransferSquare sourceRayTransfer targetRayTransfer lowerRay upperRay) :
    RestrictedTransferStatement sourceLower sourceUpper targetLower targetUpper
      lowerPlaces upperPlaces lowerRay upperRay lowerClosure upperClosure lowerDegree upperDegree
      sourceTransfer targetTransfer := by
  exact @nativeRestrictedRayTransferStatement_of_nativeSquare k
    sourceLower.carrier sourceUpper.carrier targetLower.carrier targetUpper.carrier _ _
    sourceLower.field sourceLower.baseAlgebra sourceLower.presentation.ratFuncAlgebra
    sourceLower.presentation.ratFuncTower sourceLower.presentation.functionField
    sourceLower.presentation.principalDivisors
    sourceUpper.field sourceUpper.baseAlgebra sourceUpper.presentation.ratFuncAlgebra
    sourceUpper.presentation.ratFuncTower sourceUpper.presentation.functionField
    sourceUpper.presentation.principalDivisors
    targetLower.field targetLower.baseAlgebra targetLower.presentation.ratFuncAlgebra
    targetLower.presentation.ratFuncTower targetLower.presentation.functionField
    targetLower.presentation.principalDivisors
    targetUpper.field targetUpper.baseAlgebra targetUpper.presentation.ratFuncAlgebra
    targetUpper.presentation.ratFuncTower targetUpper.presentation.functionField
    targetUpper.presentation.principalDivisors
    sourceLower.modulus sourceUpper.modulus targetLower.modulus targetUpper.modulus
    lowerPlaces upperPlaces lowerRay upperRay lowerClosure upperClosure lowerDegree upperDegree
    sourceTransfer targetTransfer sourceRayTransfer targetRayTransfer sourceArtin targetArtin
    nativeSquare

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
