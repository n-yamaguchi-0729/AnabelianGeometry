/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayCoordinateLaws
public import Nyll.AnabelianGeometry.FiniteField.RayClass.NativeRayTransferSquare
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.GeometricNativeRayConjugation

/-!
# Original conjugation in constant-stage ray coordinates

Native absolute conjugation and the actual subgroup action have the same
representatives. Surjective coordinate descent therefore supplies the
ray conjugation square for the original subgroup map.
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
  [Algebra (RatFunc k) U.functionField]
  [originalTower : let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField]
  [FunctionField k U.functionField]

local notation "K" => U.functionField
local notation "I" => FunctionField.RayClass.GeometricArtinIndex k K Ω
local notation "S[" i "]" => native k Ω c j
  (FunctionField.RayClass.GeometricArtinIndex.degree i)
local notation "C[" i "]" => Constants.carrier (constants k κ Ω c j
  (FunctionField.RayClass.GeometricArtinIndex.degree i))
local notation "π" =>
  arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "H[" i "]" => arithmeticPreimageCover π (constantDegreeOpenNormal k κ
  (FunctionField.RayClass.GeometricArtinIndex.degree i))

/-- The fixed source coordinates intertwine original ambient and native ray conjugation. -/
theorem source_conjugation :
    let _ : Algebra k K := (j ≫ c).functionFieldAlgebra
    let _ : IsScalarTower k (RatFunc k) K := originalTower
    let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let _ : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    let m : FunctionField.RayClass.Modulus k K := openSourceBoundaryModulus c j
    ∀ (i : I) (data : RayFunctionFieldData (C[i]) (Data.carrier (S[i])))
      (σ : Gal(Ω/K)) (a : TopologicalAbelianization (H[i]).toSubgroup),
    source k κ Ω c j i.degree data
        (TopologicalAbelianization.congr
          (ProCGroups.Subgroup.conjNormalContinuousMulEquiv (H[i]).toSubgroup
            (fieldSourceAbsoluteGaloisHom K Ω (U.fromSpecStalk (genericPoint U)) σ)) a) =
      geometricNativeRayConjugation k K Ω m (openSourceBoundaryModulus_le_one c j) i σ
        (source k κ Ω c j i.degree data a) := by
  intro baseAlgebra baseTower closureAlgebra closureTower m i data σ a
  let N := constantStageNativeAbelianHom k κ Ω (j ≫ c) i.degree
  let Q := quotient (S[i])
  let B := source k κ Ω c j i.degree data
  let G := TopologicalAbelianization.congr
    (ProCGroups.Subgroup.conjNormalContinuousMulEquiv (H[i]).toSubgroup
      (fieldSourceAbsoluteGaloisHom K Ω (U.fromSpecStalk (genericPoint U)) σ))
  let E := (geometricArtinStageField k K Ω i).toIntermediateField
  let A := KummerTheory.nativeSemilinearAbsoluteAbelianEquiv
    (geometricNativeStageClosureEquiv k K Ω i)
    (σ.restrictNormal E).toRingEquiv σ.toRingEquiv
    (fun x : E => (AlgEquiv.restrictNormal_commutes σ E x).symm)
  let δ := geometricNativeRayConjugation k K Ω m
    (openSourceBoundaryModulus_le_one c j) i σ
  have hsurjective := constantStageNativeAbelianHom_surjective k κ Ω (j ≫ c) i.degree
  have hsource := constantStageNativeAbelianHom_conjugation k κ Ω (j ≫ c) i.degree σ
  have hrepresentative := source_absolute k κ Ω c j i.degree data
  have hquotient := geometricNativeRayConjugation_mk k K Ω m
    (openSourceBoundaryModulus_le_one c j) i σ
  have square := nativeRayTransferSquare_of_surjective
    N N Q Q A A id id G δ B B hsurjective hsource
    (fun z => (hquotient z).symm) (fun _ => rfl) hrepresentative hrepresentative
  exact square a

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
