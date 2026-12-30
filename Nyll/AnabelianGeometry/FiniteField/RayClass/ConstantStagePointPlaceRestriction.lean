/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStagePointPlaces
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageSourceTower
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.GeometricArtinBoundaryStages

/-!
# Restriction in fixed closed-point place coordinates

The supplied-source restriction theorem identifies the retained point-place
coordinates at the two stages, using the original compactification projection.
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
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X U : Scheme} [IsIntegral X] [IsNormalIntegral X]
  [IsIntegral U] [IsNormalIntegral U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : U ⟶ X) [IsOpenImmersion j]
  [originalRatFuncAlgebra : Algebra (RatFunc k) U.functionField]
  [originalRatFuncTower : let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField]
  [originalFunctionField : FunctionField k U.functionField]

local notation "K" => U.functionField
local notation "I" => GeometricArtinIndex k K Ω
local notation "E[" n "]" =>
  FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n)

/-- The stored place of a projected point is the restriction of its upper-stage place. -/
theorem pointPlaces_restrict :
    let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian c
    let : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
    let : Algebra k K := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) K := originalRatFuncTower
    let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i l : I) (hil : i ≤ l)
      (y : closedPoints (constantBaseChangeCompactification k E[l.degree] c)),
    pointPlaces k κ Ω c j i.degree
        (finiteSourceClosedPoint (constantStageCompactificationProjection k κ Ω c j i l hil) y) =
      geometricArtinStagePlaceRestrict k K Ω i l hil (pointPlaces k κ Ω c j l.degree y) := by
  intro compactNoetherian openNoetherian baseAlgebra baseTower closureAlgebra closureTower
    i l hil y
  have supplied := constantStageSourcePlace_restrict_tower k κ Ω c j i l hil y
  dsimp (config := { zetaDelta := true, instances := true }) only
    [pointPlaces, native, constants, geometricArtinStageField, Equiv.trans_apply] at supplied ⊢
  simp only [Place.constantFieldEquiv_symm_apply]
  with_reducible_and_instances exact supplied.symm

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
