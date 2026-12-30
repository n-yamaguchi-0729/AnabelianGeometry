/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantPointStageGeometry
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayConstants
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageBoundary
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces

/-!
# Closed-point coordinates on one native stage's places

The actual generic source and the proved geometry of its compactification
identify its closed points with the places of the stored native carrier.
Forgetting the enlarged constants uses their retained action and tower.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve FunctionField EtaleFundamentalGroups.Inertia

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
  (n : ℕ) [NeZero n]

local notation "E" =>
  FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n)
local notation "W" =>
  (CategoryTheory.Functor.obj (pullback (j ≫ c))) (originalConstantFieldCover k E)
local notation "cE" => constantBaseChangeCompactificationStructure k E c

/-- The literal supplied-source place of each closed point, over the original constants. -/
noncomputable def pointPlaces :
    closedPoints (constantBaseChangeCompactification k E c) ≃
      Place k (native k Ω c j n).carrier := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian c
  letI : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
  letI : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
  letI : IsScalarTower k (RatFunc k) U.functionField := originalRatFuncTower
  letI : Algebra k Ω :=
    ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
  letI : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let F := (fullConstantDegreeStage k U.functionField Ω n).toIntermediateField
  let geometry := ConstantPointStageGeometry.canonical (k := k) (κ := κ)
    (n := n) (c := c) (j := j)
  letI : IsIntegral (W).left := geometry.openIntegral
  letI : SmoothOfRelativeDimension 1 cE := geometry.compactSmooth
  let constantData := constants k κ Ω c j n
  letI : Algebra E F := constantData.stageAlgebra
  letI : IsScalarTower k E F :=
    @id (@IsScalarTower k E F Algebra.toSMul
      (constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n).toSMul Algebra.toSMul)
      constantData.tower
  letI : IsDominant (constantDegreeStageGenericSource k κ Ω (j ≫ c) n) :=
    constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
  letI : IsPreimmersion (constantDegreeStageGenericSource k κ Ω (j ≫ c) n) :=
    constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
  exact (genericSourcePlaceEquiv cE (constantBaseChangeOpen k E c j)
    (constantDegreeStageGenericSource k κ Ω (j ≫ c) n)
    (constantStageGenericSource_base k κ Ω c j n)).trans
      (Place.constantFieldEquiv k E : Place k F ≃ Place E F).symm

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
