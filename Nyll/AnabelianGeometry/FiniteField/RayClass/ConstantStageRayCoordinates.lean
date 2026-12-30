/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayConstants
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageNativeTransfer

/-!
# Arithmetic subgroup coordinates on a fixed constant-stage ray group

The original subgroup-to-ray map is formed with the stored native data
and the original supplied presentation over the enlarged constants.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve FunctionField FunctionField.RayClass LocalClassFieldTheory
open ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData

attribute [local instance] Data.field Data.baseAlgebra
  Constants.field Constants.finite Constants.baseAlgebra Constants.finiteDimensional
  Constants.stageAlgebra Constants.tower
  GeometricallyIrreducible.geometricallyConnected
  constantStageBoundary_openGeometricallyIntegral

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X U : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : U ⟶ X) [IsOpenImmersion j]
  [Algebra (RatFunc k) U.functionField]
  [originalTower : let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField]
  [FunctionField k U.functionField]
  (n : ℕ) [NeZero n]

local notation "S" => native k Ω c j n
local notation "C" => Constants.carrier (constants k κ Ω c j n)
local notation "L" => Data.carrier (native k Ω c j n)
local notation "π" =>
  arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "H" => OpenSubgroup.toSubgroup (OpenNormalSubgroup.toOpenSubgroup
  (arithmeticPreimageCover π (constantDegreeOpenNormal k κ n)))

/-- The original subgroup map, evaluated with the stored stage structures. -/
noncomputable def source (data : RayFunctionFieldData C L) :
    TopologicalAbelianization H →* RayGroup S := by
  letI : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
  letI : IsScalarTower k (RatFunc k) U.functionField := originalTower
  letI : Algebra k Ω :=
    ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
  letI : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let F := (fullConstantDegreeStage k U.functionField Ω n).toIntermediateField
  let E := (finiteConstantsInClosure k κ n).toIntermediateField
  letI : IsScalarTower k U.functionField F := IntermediateField.isScalarTower F
  letI : FiniteDimensional U.functionField F :=
    (fullConstantDegreeStage k U.functionField Ω n).finiteDimensional
  letI : Algebra E F := constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
  letI : IsScalarTower k E F := constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
  letI : Algebra (RatFunc k) F := (S).presentation.ratFuncAlgebra
  letI : IsScalarTower k (RatFunc k) F := (S).presentation.ratFuncTower
  letI : FunctionField k F := (S).presentation.functionField
  letI : HasPrincipalDivisors k F := (S).presentation.principalDivisors
  letI : Algebra (RatFunc E) F := data.ratFuncAlgebra
  letI : IsScalarTower E (RatFunc E) F := data.ratFuncTower
  letI : FunctionField E F := data.functionField
  letI : HasPrincipalDivisors E F := data.principalDivisors
  exact constantStageRayPreimageHom k κ Ω c j n

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
