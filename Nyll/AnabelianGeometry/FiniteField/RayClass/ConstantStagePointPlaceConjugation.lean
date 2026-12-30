/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStagePointPlaces
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStagePointConjugation
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints

/-!
# Ambient conjugation in the retained point-place coordinates

The original supplied-source theorem identifies field restriction with
the inverse first-cover action on the same original closed center.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve FunctionField FunctionField.RayClass EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData

attribute [local instance] Data.field Data.baseAlgebra
  ConstantPointStageGeometry.constantsSpecEtale
  ConstantPointStageGeometry.constantsFiniteDimensional
  GeometricallyIrreducible.geometricallyConnected
  constantStageBoundary_openGeometricallyIntegral

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X U : Scheme} [IsIntegral X] [IsNormalIntegral X]
  [IsIntegral U] [IsNormalIntegral U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : U ⟶ X) [IsOpenImmersion j]
  [originalRatFuncAlgebra : Algebra (RatFunc k) U.functionField]
  [originalRatFuncTower : let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField]
  [originalFunctionField : FunctionField k U.functionField]
  (n : ℕ) [NeZero n]

local notation "K" => U.functionField
local notation "L" =>
  FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k K Ω n)
local notation "π" =>
  arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)

/-- Literal field restriction is the inverse original first-cover action on point coordinates. -/
theorem pointPlaces_conjugation :
    let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian c
    let : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
    let : Algebra k K := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K := originalRatFuncTower
    let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (σ : Gal(Ω/K)) (x : FirstCoverClosedPoint j Ω π),
    fieldIsoPlaceRestrict ((σ.restrictNormal L).restrictScalars k)
        (pointPlaces k κ Ω c j n (constantStageClosedPointOfOriginalFirst k κ Ω c j n x)) =
      pointPlaces k κ Ω c j n (constantStageClosedPointOfOriginalFirst k κ Ω c j n
        (firstNormalizationGaloisMap Ω π σ⁻¹ • x)) := by
  intro compactNoetherian openNoetherian baseAlgebra baseTower closureAlgebra closureTower σ x
  have supplied := constantStageSourcePlace_conjugation k κ Ω c j n σ x
  dsimp (config := { zetaDelta := true, instances := true }) only
    [pointPlaces, native, constants, Equiv.trans_apply] at supplied ⊢
  simp only [Place.constantFieldEquiv_symm_apply]
  with_reducible_and_instances exact supplied

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
