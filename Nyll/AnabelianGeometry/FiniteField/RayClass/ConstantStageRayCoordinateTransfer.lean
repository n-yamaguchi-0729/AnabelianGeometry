/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayCoordinateLaws
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRaySourceTransferStatement
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayQuotientTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageNativeCoordinatesTransfer
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.GeometricNativeRayTransfer

/-!
# Transfer in the original arithmetic subgroup coordinates

The native absolute transfer square descends through the original
surjective subgroup coordinates. The stored stage presentations supply
the ray quotients, and their representative formulas supply both sides
of the descent square.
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
  GeometricallyIntegral.comp_of_isOpenImmersion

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

/-- Compute the upper ray representative after native absolute transfer. -/
private theorem source_transfer_native_representative :
    let : Algebra k K := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K := originalRatFuncTower
    let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i l : I) (hil : i ≤ l)
      (upperData : RayFunctionFieldData C[l.degree] (Data.carrier S[l.degree]))
      (z : Absolute S[i.degree]),
    source k κ Ω c j l.degree upperData
        (openNormalInclusionTransfer H[l.degree] H[i.degree]
          (constantStagePreimage_antitone k κ Ω (j ≫ c) i l hil)
          (constantStageNativeAbelianHom k κ Ω (j ≫ c) i.degree z)) =
      quotient S[l.degree] (geometricNativeAbsoluteTransition k K Ω i l hil z) := by
  intro originalBaseAlgebra originalBaseTower originalClosureAlgebra originalClosureTower
    i l hil upperData z
  exact (congrArg (source k κ Ω c j l.degree upperData)
    (nativeCoordinates_transfer k κ Ω c j i l hil z).symm).trans
      (source_absolute k κ Ω c j l.degree upperData
        (geometricNativeAbsoluteTransition k K Ω i l hil z))

/-- Transfer on native representatives is the original ray transition. -/
private theorem source_transfer_absolute :
    let : Algebra k K := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K := originalRatFuncTower
    let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    let originalModulus : FunctionField.RayClass.Modulus k K := openSourceBoundaryModulus c j
    ∀ (i l : I) (hil : i ≤ l)
      (upperData : RayFunctionFieldData C[l.degree] (Data.carrier S[l.degree]))
      (z : Absolute S[i.degree]),
    source k κ Ω c j l.degree upperData
        (openNormalInclusionTransfer H[l.degree] H[i.degree]
          (constantStagePreimage_antitone k κ Ω (j ≫ c) i l hil)
          (constantStageNativeAbelianHom k κ Ω (j ≫ c) i.degree z)) =
      geometricNativeRayTransition k K Ω originalModulus
        (openSourceBoundaryModulus_le_one c j) i l hil (quotient S[i.degree] z) := by
  intro originalBaseAlgebra originalBaseTower originalClosureAlgebra originalClosureTower
    originalModulus i l hil upperData z
  have nativeBoundary := source_transfer_native_representative k κ Ω c j i l hil upperData z
  have quotientBoundary := quotient_transfer k Ω c j i l hil z
  have composedBoundary := nativeBoundary.trans quotientBoundary
  exact composedBoundary

/-- A chosen native representative computes the same actual subgroup transfer. -/
private theorem source_transfer_of_preimage :
    let : Algebra k K := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K := originalRatFuncTower
    let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    let originalModulus : FunctionField.RayClass.Modulus k K := openSourceBoundaryModulus c j
    ∀ (i l : I) (hil : i ≤ l)
      (lowerData : RayFunctionFieldData C[i.degree] (Data.carrier S[i.degree]))
      (upperData : RayFunctionFieldData C[l.degree] (Data.carrier S[l.degree]))
      (a : TopologicalAbelianization (H[i.degree]).toSubgroup)
      (z : Absolute S[i.degree])
      (_ : constantStageNativeAbelianHom k κ Ω (j ≫ c) i.degree z = a),
    source k κ Ω c j l.degree upperData
        (openNormalInclusionTransfer H[l.degree] H[i.degree]
          (constantStagePreimage_antitone k κ Ω (j ≫ c) i l hil) a) =
      geometricNativeRayTransition k K Ω originalModulus
        (openSourceBoundaryModulus_le_one c j) i l hil
        (source k κ Ω c j i.degree lowerData a) := by
  intro originalBaseAlgebra originalBaseTower originalClosureAlgebra originalClosureTower
    originalModulus i l hil lowerData upperData a z hz
  have representative := source_transfer_absolute k κ Ω c j i l hil upperData z
  have lowerRepresentative := source_absolute k κ Ω c j i.degree lowerData z
  rw [hz] at representative lowerRepresentative
  rw [← lowerRepresentative] at representative
  exact representative

/-- The actual subgroup transfer has the original native ray transition as its image. -/
theorem source_transfer :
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
        (source k κ Ω c j i.degree lowerData a) := by
  intro originalBaseAlgebra originalBaseTower originalClosureAlgebra originalClosureTower
    originalModulus i l hil lowerData upperData a
  have witness := nativeCoordinates_surjective k κ Ω c j i a
  have supplied := source_transfer_of_preimage k κ Ω c j i l hil lowerData upperData a
    (Classical.choose witness) (Classical.choose_spec witness)
  exact supplied

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
