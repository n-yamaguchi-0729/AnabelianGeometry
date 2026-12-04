/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.AnabelianGeometry.WeightFiltration.SeparableGenericPointAlgebra
public import Nyll.AlgebraicCurves.Models.FunctionFields.OpenPairFunctionField
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalMarkedConstantCompositum
public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.OriginalMarkedConstantStageInclusion
public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.OriginalMarkedConstantStageGeneration
public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.OriginalGeometricPlaceRestriction
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantBaseChangeTower
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Nyll.AnabelianGeometry.WeightFiltration.MatchedGenericArithmeticCoefficient
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionGalois
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap
public import Nyll.SchemeTheory.FunctionFields.Functoriality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Original geometric places at the same marked finite constant stage

The original chart keeps its original coefficient algebra and its original
point-place correspondence. The existing marked inclusion puts the same
finite constant stage in that original function field. Its original-field
square supplies the intervening scalar tower; the existing generation
theorem supplies integrality.

Restriction through this stage therefore has the same original closed-point
center as direct restriction. The literal open-pair projection also proves
the boundary criterion. Neither a new model nor a boundary comparison is
assumed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve TopologicalSpace
open AnabelianGeometry.WeightFiltration FunctionField EtaleFundamentalGroups.Inertia

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosed κ] [Algebra.IsAlgebraic k κ]
  {C X : Scheme} [IsIntegral X] (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : X ⟶ C) [IsOpenImmersion j]
  (M : TameGenericMarking k κ (j ≫ c)) (n : ℕ) [NeZero n]

local notation "b" => Spec.algebraMap k κ
local notation "Cbar" => (pullback b c : Scheme)
local notation "Xbar" => (pullback b (j ≫ c) : Scheme)
local notation "pC" => pullback.snd b c
local notation "pX" => pullback.snd b (j ≫ c)
local notation "cbar" => pullback.fst b c
local notation "jbar" => coefficientModelMap b c j
local notation "q" => ((jbar) ≫ (cbar))
local notation "Lgeom" => Scheme.functionField Xbar
local notation "Ω₀" => SeparableClosure (Scheme.functionField X)
local notation "Eₙ" =>
  FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k Ω₀ n)
local notation "Fₙ" => constantExtensionStage (K := X.functionField) Eₙ
local notation "Mgeo" => originalGeometricOpenPairModel k κ c j

/-- Restricting any original geometric place through the same marked finite
constant stage preserves its actual projected center. Its original boundary
membership is precisely that of the resulting original arithmetic place. -/
theorem TameGenericMarking.originalGeometricModel_constantStage_restrict
    (v : Place κ Lgeom) :
    let _ : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra k Ω₀ := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω₀ :=
      genericExtensionMorphism_scalarTower_of_coefficient (j ≫ c) M.overBase
    let _ : Algebra k Lgeom := ((algebraMap κ Lgeom).comp (algebraMap k κ)).toAlgebra
    let hdense : DenseRange (pX) :=
      TameGenericMarking.projection_denseRange k κ (j ≫ c) M
    let _ : Algebra X.functionField Lgeom := (pX).functionFieldAlgebraOfDenseRange hdense
    let hsq : IsPullback (pX) (q) (j ≫ c) b := by
      rw [originalGeometricOpen_structure k κ c j]
      exact (IsPullback.of_hasPullback b (j ≫ c)).flip
    let _ : IsScalarTower k κ Lgeom := IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower k X.functionField Lgeom :=
      IsScalarTower.of_algebraMap_eq (fun a =>
        (functionFieldMap_constantPullback_commutes (j ≫ c) (pX) (q) hsq hdense a).symm)
    let _ : Algebra Fₙ Lgeom :=
      (TameGenericMarking.constantStageInclusion k κ (j ≫ c) M n).toAlgebra
    let _ : IsScalarTower X.functionField Fₙ Lgeom :=
      TameGenericMarking.constantStageInclusion_originalScalarTower k κ (j ≫ c) M n
    let _ : IsScalarTower k X.functionField Fₙ :=
      IsScalarTower.of_algebraMap_eq (fun a =>
        Subtype.ext (IsScalarTower.algebraMap_apply k X.functionField Ω₀ a))
    let _ : IsScalarTower k Fₙ Lgeom := IsScalarTower.to₁₃₄ k X.functionField Fₙ Lgeom
    let _ : Algebra.IsIntegral Fₙ Lgeom :=
      (TameGenericMarking.constantStage_isIntegral_and_adjoin k κ (j ≫ c) M n).1
    let w : Place k Fₙ := (v.forgetConstants (K := k)).restrict Fₙ
    ∃ x : closedPoints C,
      x.val = (pC) ((Mgeo).placeEquiv.symm v).val ∧
      w.restrict X.functionField = openSourcePlaceEquiv c j x ∧
      (w.restrict X.functionField ∈ openSourceBoundaryPlaces c j ↔
        v ∈ (Mgeo).openBoundaryPlaces (show Xbar ⟶ (Mgeo).C from jbar)) := by
  intro properIntegral originalAlgebra baseAlgebra ambientTower groundAlgebra
    hdense fieldAlgebra hsq coefficientTower originalTower stageAlgebra
    originalStageTower groundStageTower stageTower stageIntegral w
  have fieldIntegral : Algebra.IsIntegral X.functionField Lgeom :=
    (constantPullback_functionField_isIntegral_and_adjoin
      (j ≫ c) (pX) (q) hsq hdense).1
  let y : closedPoints Cbar := (Mgeo).placeEquiv.symm v
  have hy : (Mgeo).placeOfPoint y = v :=
    ((Mgeo).placeEquiv_apply y).symm.trans ((Mgeo).placeEquiv.apply_symm_apply v)
  obtain ⟨x, hx, hrestriction⟩ :=
    TameGenericMarking.originalGeometricModel_place_restrict k κ c j M y
  have hdirect : (v.forgetConstants (K := k)).restrict X.functionField =
      openSourcePlaceEquiv c j x :=
    (congrArg (fun z : Place κ Lgeom =>
      (z.forgetConstants (K := k)).restrict X.functionField) hy).symm.trans hrestriction
  have selfStageTower : IsScalarTower k k Fₙ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hstep : w.restrict X.functionField =
      (v.forgetConstants (K := k)).restrict X.functionField :=
    Place.restrictConstants_tower (k := k) (E := k) (Ω := κ)
      (K := X.functionField) (L := Fₙ) (M := Lgeom) v
  have hstage : w.restrict X.functionField = openSourcePlaceEquiv c j x :=
    hstep.trans hdirect
  have hboundary : openSourcePlaceEquiv c j x ∈ openSourceBoundaryPlaces c j ↔
      x.val ∉ Set.range j := openSourcePlaceEquiv_mem_boundary_iff c j x
  have hcenter : x.val ∉ Set.range j ↔ y.val ∉ Set.range (jbar) := by
    rw [hx, range_originalGeometricOpen k κ c j]
    exact Iff.rfl
  refine ⟨x, hx, hstage, ?_⟩
  exact (Iff.of_eq (congrArg
    (fun u : Place k X.functionField => u ∈ openSourceBoundaryPlaces c j) hstage)).trans
      (hboundary.trans hcenter)

end EtaleFundamentalGroups.Tame
