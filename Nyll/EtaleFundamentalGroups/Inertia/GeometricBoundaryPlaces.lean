/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayBaseChange
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricConstantExtension
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.GeometricArtinFiniteBoundaryStages
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.EtaleFundamentalGroups.Inertia.ConstantBoundaryPlaces
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The literal geometric boundary in the original geometric function field

The actual constant base change of the compactification has the geometric
function field used by the Artin-kernel limit. Its proved germ comparison
identifies the restriction of each model place with the original place at
the projected closed point. No point-place compatibility is assumed.

The resulting correspondence identifies the complement of the actual
pulled-back open immersion with the support of the original reduced ray
modulus. Three geometric boundary points therefore give three actual
geometric places and cofinal finite stages where all three remain distinct.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open FunctionField FunctionField.RayClass
open AlgebraicGeometry.SmoothProperCurve

namespace EtaleFundamentalGroups.Inertia

attribute [local instance]
  Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring
  Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring

section SuppliedSource

variable {k F Ω : Type u} [Field k] [Finite k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
    [IsSepClosed Ω]

local notation "C" => separableClosure k Ω
local notation "G" => geometricConstantExtension k F Ω

local instance geometricBoundaryConstants : Algebra C G :=
  constantAlgebra (K := F) C

local instance geometricBoundaryConstantTower : IsScalarTower k C G :=
  constantScalarTower (K := F) C

end SuppliedSource

section OriginalOpen

variable {k : Type u} [Field k] [Finite k]
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [GeometricallyIntegral c]
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]

variable (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [Algebra k Ω] [IsSepClosed Ω]

local notation "F" => U.functionField
local notation "C" => separableClosure k Ω
local notation "G" => geometricConstantExtension k F Ω
local notation "Y" => (pullback c (specMap k C) : Scheme)
local notation "pr" => pullback.fst c (specMap k C)

attribute [local instance]
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion smoothOpenCurve
  geometricBoundaryConstants geometricBoundaryConstantTower

variable [Algebra (RatFunc k) U.functionField]

/-- Three distinct closed points of the literal geometric boundary give
three distinct places of M1's actual geometric field. Their restrictions
have exponent one in the original modulus, and all three stay distinct
on a cofinal family of good finite Artin stages. -/
theorem exists_three_openSourceGeometricBoundaryStages
    (z : Fin 3 → closedPoints Y) (hz : Function.Injective z)
    (hboundary : ∀ a, (z a).val ∉ Set.range (pullback.snd j pr)) :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [IsScalarTower k U.functionField Ω] [IsScalarTower k (RatFunc k) F] [FunctionField k F],
    ∃ W : Fin 3 → Place C G, Function.Injective W ∧
      (∀ a, openSourceBoundaryModulus c j
        (algebraicConstantPlaceRestrict (K := F) C F (W a)) = 1) ∧
      openSourceBoundaryModulus c j ≠ 0 ∧
      ∀ i : GeometricArtinIndex k F Ω,
        ∃ s : GeometricArtinIndex k F Ω, i ≤ s ∧
          ∀ l : GeometricArtinIndex k F Ω, s ≤ l →
            Function.Injective (fun a => geometricArtinPlaceAtStage k F Ω l (W a)) ∧
            (∀ a, reindexAlongPlaces (geometricArtinStageField k F Ω l)
              (openSourceBoundaryModulus c j)
              (geometricArtinPlaceAtStage k F Ω l (W a)) = 1) ∧
            ∀ v : Place k (geometricArtinStageField k F Ω l),
              ∃ w : Place k (geometricArtinStageField k F Ω l), w ≠ v ∧
                reindexAlongPlaces (geometricArtinStageField k F Ω l)
                  (openSourceBoundaryModulus c j) w ≠ 0 := by
  intro baseAlgebra hTower hRatTower hFunctionField
  obtain ⟨e, he⟩ := exists_openSourceConstantBoundaryPlaceEquiv c j Ω C
  let W : Fin 3 → Place C G := fun a => e (z a)
  have hW : Function.Injective W := e.injective.comp hz
  have hWboundary (a : Fin 3) : openSourceBoundaryModulus c j
      (algebraicConstantPlaceRestrict (K := F) C F (W a)) = 1 :=
    (he (z a)).mpr (hboundary a)
  refine ⟨W, hW, hWboundary, ?_, ?_⟩
  · intro hzero
    have h := hWboundary 0
    rw [hzero, zero_apply] at h
    exact Nat.zero_ne_one h
  · intro i
    exact exists_geometricArtinStage_separating_boundary_finite k F Ω
      (openSourceBoundaryModulus c j) W hW hWboundary 0 1 (by decide) i

end OriginalOpen

end EtaleFundamentalGroups.Inertia
