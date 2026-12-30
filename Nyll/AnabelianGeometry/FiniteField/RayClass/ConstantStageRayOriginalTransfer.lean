/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayCoordinateTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayTransition

/-!
# Original subgroup transfer through the fixed curve transition

The original source-transfer law is exposed using the curve's same fixed
transition owner. All original data and representatives are unchanged.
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

omit [IsNormalIntegral X] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [GeometricallyIntegral c] in
/-- Compare the actual homomorphisms before applying their function coercions. -/
private theorem originalRayTransition_eq_actual :
    let : Algebra k K := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K := originalRatFuncTower
    let : Algebra k Ω :=
      ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    let originalModulus : FunctionField.RayClass.Modulus k K := openSourceBoundaryModulus c j
    ∀ (i l : I) (hil : i ≤ l),
    originalRayTransition k Ω c j i l hil =
      geometricNativeRayTransition k K Ω originalModulus
        (openSourceBoundaryModulus_le_one c j) i l hil := by
  intro originalBaseAlgebra originalBaseTower originalClosureAlgebra originalClosureTower
    originalModulus i l hil
  rfl

/-- The actual subgroup transfer has the original native ray transition as its image. -/
theorem source_transfer_original :
    let : Algebra k K := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K := originalRatFuncTower
    let : Algebra k Ω :=
      ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i l : I) (hil : i ≤ l)
      (lowerData : RayFunctionFieldData C[i.degree] (Data.carrier S[i.degree]))
      (upperData : RayFunctionFieldData C[l.degree] (Data.carrier S[l.degree]))
      (a : TopologicalAbelianization (H[i.degree]).toSubgroup),
    source k κ Ω c j l.degree upperData
        (openNormalInclusionTransfer H[l.degree] H[i.degree]
          (constantStagePreimage_antitone k κ Ω (j ≫ c) i l hil) a) =
      originalRayTransition k Ω c j i l hil
        (source k κ Ω c j i.degree lowerData a) := by
  intro originalBaseAlgebra originalBaseTower originalClosureAlgebra originalClosureTower
    i l hil lowerData upperData a
  have supplied := source_transfer k κ Ω c j i l hil lowerData upperData a
  have transition := originalRayTransition_eq_actual k Ω c j i l hil
  have pointwise := congrArg
    (fun f : _ →ₜ* _ => f (source k κ Ω c j i.degree lowerData a)) transition.symm
  exact supplied.trans pointwise

/-- Original source transfer stated directly at its two constant degrees. -/
theorem source_transfer_original_degree :
    let : Algebra k K := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K := originalRatFuncTower
    let : Algebra k Ω :=
      ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (n m : ℕ+) (h : (⟨n⟩ : I) ≤ ⟨m⟩)
      (lowerData : RayFunctionFieldData C[n] (Data.carrier S[n]))
      (upperData : RayFunctionFieldData C[m] (Data.carrier S[m]))
      (a : TopologicalAbelianization (H[n]).toSubgroup),
    source k κ Ω c j m upperData
        (openNormalInclusionTransfer H[m] H[n]
          (constantStagePreimage_antitone k κ Ω (j ≫ c) ⟨n⟩ ⟨m⟩ h) a) =
      originalRayTransition k Ω c j ⟨n⟩ ⟨m⟩ h
        (source k κ Ω c j n lowerData a) := by
  intro base tower closure closureTower n m h lowerData upperData a
  have supplied := source_transfer_original k κ Ω c j ⟨n⟩ ⟨m⟩ h lowerData upperData a
  dsimp only [GeometricArtinIndex.degree] at supplied
  exact supplied

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
