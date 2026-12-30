/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageComparison
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageNativeTransfer

/-!
# Native subgroup coordinates on the stored absolute groups

The original coordinate maps and absolute transition are fixed as maps
between the stored carriers before using their surjectivity and transfer
laws. Each law retains the original canonical geometric supplier.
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

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X U : Scheme} [IsIntegral X]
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
local notation "π" =>
  arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "H[" n "]" => arithmeticPreimageCover π (constantDegreeOpenNormal k κ n)

/-- The original native coordinates are surjective on the stored absolute carrier. -/
theorem nativeCoordinates_surjective :
    let : Algebra k K := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K := originalRatFuncTower
    let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i : I),
    let coordinates : Absolute S[i.degree] → TopologicalAbelianization (H[i.degree]).toSubgroup :=
      constantStageNativeAbelianHom k κ Ω (j ≫ c) i.degree
    Function.Surjective coordinates := by
  intro baseAlgebra baseTower closureAlgebra closureTower i coordinates
  have supplied := constantStageNativeAbelianHom_surjective k κ Ω (j ≫ c) i.degree
  exact supplied

/-- The original absolute transfer square has the same stored absolute carriers. -/
theorem nativeCoordinates_transfer :
    let : Algebra k K := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K := originalRatFuncTower
    let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i l : I) (hil : i ≤ l),
    let lowerNative : Absolute S[i.degree] → TopologicalAbelianization (H[i.degree]).toSubgroup :=
      constantStageNativeAbelianHom k κ Ω (j ≫ c) i.degree
    let upperNative : Absolute S[l.degree] → TopologicalAbelianization (H[l.degree]).toSubgroup :=
      constantStageNativeAbelianHom k κ Ω (j ≫ c) l.degree
    let nativeTransfer : Absolute S[i.degree] → Absolute S[l.degree] :=
      geometricNativeAbsoluteTransition k K Ω i l hil
    ∀ z, upperNative (nativeTransfer z) =
      openNormalInclusionTransfer H[l.degree] H[i.degree]
        (constantStagePreimage_antitone k κ Ω (j ≫ c) i l hil) (lowerNative z) := by
  intro baseAlgebra baseTower closureAlgebra closureTower i l hil
    lowerNative upperNative nativeTransfer z
  have supplied := constantStageNativeAbelianHom_transfer k κ Ω (j ≫ c) i l hil z
  exact supplied

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
