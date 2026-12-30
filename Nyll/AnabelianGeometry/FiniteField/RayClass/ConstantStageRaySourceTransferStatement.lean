/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayCoordinates
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.GeometricNativeRayTransfer

/-!
# The actual arithmetic-coordinate transfer square

This proposition fixes the original constant-stage source maps and the
original native ray transition before proving their compatibility.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve FunctionField FunctionField.RayClass LocalClassFieldTheory
open ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame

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
  [originalRatFuncAlgebra : Algebra (RatFunc k) U.functionField]
  [originalRatFuncTower : let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField]
  [originalFunctionField : FunctionField k U.functionField]

local notation "K" => U.functionField
local notation "I" => GeometricArtinIndex k K Ω
local notation "S[" n "]" => native k Ω c j n
local notation "C[" n "]" => Constants.carrier (constants k κ Ω c j n)
local notation "π" =>
  arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "H[" n "]" => arithmeticPreimageCover π (constantDegreeOpenNormal k κ n)

/-- The original subgroup transfer has the actual native ray transition as its image. -/
def SourceTransferStatement : Prop :=
    let : Algebra k K := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K := originalRatFuncTower
    let : Algebra k Ω :=
      ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    let originalModulus : FunctionField.RayClass.Modulus k K := openSourceBoundaryModulus c j
    ∀ (i l : I) (hil : i ≤ l)
      (lowerData : RayFunctionFieldData C[i.degree] (Data.carrier S[i.degree]))
      (upperData : RayFunctionFieldData C[l.degree] (Data.carrier S[l.degree]))
      (a : TopologicalAbelianization (H[i.degree]).toSubgroup),
    source k κ Ω c j l.degree upperData
        (openNormalInclusionTransfer H[l.degree] H[i.degree]
          (constantStagePreimage_antitone k κ Ω (j ≫ c) i l hil) a) =
      geometricNativeRayTransition k K Ω originalModulus
        (openSourceBoundaryModulus_le_one c j) i l hil
        (source k κ Ω c j i.degree lowerData a)

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
