/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayCoordinates
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageComparison

/-!
# Surjective coordinates and original representatives

The fixed-stage subgroup map has the surjectivity and representative
formula proved for the original source map, using the same stored data.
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
  {X U : Scheme} [IsIntegral X] [IsNormalIntegral X]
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

/-- The original arithmetic subgroup coordinates cover the whole native ray group. -/
theorem source_surjective (data : RayFunctionFieldData C L) :
    Function.Surjective (source k κ Ω c j n data) := by
  let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
  let : IsScalarTower k (RatFunc k) U.functionField := originalTower
  let : Algebra k Ω :=
    ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
  let : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let F := (fullConstantDegreeStage k U.functionField Ω n).toIntermediateField
  let E := (finiteConstantsInClosure k κ n).toIntermediateField
  let : IsScalarTower k U.functionField F := IntermediateField.isScalarTower F
  let : FiniteDimensional U.functionField F :=
    (fullConstantDegreeStage k U.functionField Ω n).finiteDimensional
  let : Algebra E F := constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
  let : IsScalarTower k E F := constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
  let : Algebra (RatFunc k) F := (S).presentation.ratFuncAlgebra
  let : IsScalarTower k (RatFunc k) F := (S).presentation.ratFuncTower
  let : FunctionField k F := (S).presentation.functionField
  let : HasPrincipalDivisors k F := (S).presentation.principalDivisors
  let : Algebra (RatFunc E) F := data.ratFuncAlgebra
  let : IsScalarTower E (RatFunc E) F := data.ratFuncTower
  let : FunctionField E F := data.functionField
  let : HasPrincipalDivisors E F := data.principalDivisors
  have supplied := constantStageRayPreimageHom_surjective k κ Ω c j n
  exact supplied

/-- Original native absolute classes retain their literal ray representatives. -/
theorem source_absolute (data : RayFunctionFieldData C L)
    (a : Absolute S) :
    source k κ Ω c j n data (constantStageNativeAbelianHom k κ Ω (j ≫ c) n a) =
      quotient S a := by
  let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
  let : IsScalarTower k (RatFunc k) U.functionField := originalTower
  let : Algebra k Ω :=
    ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
  let : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let F := (fullConstantDegreeStage k U.functionField Ω n).toIntermediateField
  let E := (finiteConstantsInClosure k κ n).toIntermediateField
  let : IsScalarTower k U.functionField F := IntermediateField.isScalarTower F
  let : FiniteDimensional U.functionField F :=
    (fullConstantDegreeStage k U.functionField Ω n).finiteDimensional
  let : Algebra E F := constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
  let : IsScalarTower k E F := constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
  let : Algebra (RatFunc k) F := (S).presentation.ratFuncAlgebra
  let : IsScalarTower k (RatFunc k) F := (S).presentation.ratFuncTower
  let : FunctionField k F := (S).presentation.functionField
  let : HasPrincipalDivisors k F := (S).presentation.principalDivisors
  let : Algebra (RatFunc E) F := data.ratFuncAlgebra
  let : IsScalarTower E (RatFunc E) F := data.ratFuncTower
  let : FunctionField E F := data.functionField
  let : HasPrincipalDivisors E F := data.principalDivisors
  have supplied := constantStageRayPreimageHom_absolute k κ Ω c j n a
  exact supplied

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
