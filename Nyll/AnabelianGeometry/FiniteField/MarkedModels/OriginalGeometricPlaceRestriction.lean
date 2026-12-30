/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AlgebraicCurves.Models.FunctionFields.OpenPairFunctionField
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalMarkedConstantCompositum
public import Nyll.AlgebraicCurves.Models.FunctionFields.OriginalOpenPairPlaces
public import Nyll.EtaleFundamentalGroups.Inertia.SourcePlaceRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedImageSourcePlaceRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointSourceRayInertia
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Nyll.SchemeTheory.FunctionFields.Functoriality
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Algebraic.Integral
public import Nyll.AlgebraicCurves.FunctionFields.ConstantPullbackGeneration
public import Nyll.SchemeTheory.FunctionFields.GeometricFullConstants
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ForgetConstantsRestrictEq
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointRayInertia

/-!
# Direct restriction from the original geometric chart

The original proper projection has the same generic-source square as its original open
projection. Algebraic constants make this proper projection integral and hence closed, even
when the constant extension is infinite. The generation theorem supplies integrality of the
actual function-field extension. These concrete facts identify restriction of each original
model place with the source place of its actual image point.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve TopologicalSpace
open EtaleFundamentalGroups.Inertia

namespace EtaleFundamentalGroups.Tame

attribute [local instance]
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosed κ]
  {C X : Scheme.{u}} [IsIntegral X] (c : C ⟶ Spec (.of k))
  [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j]

local notation "b" => Spec.algebraMap k κ
local notation "Cbar" => (pullback b c : Scheme)
local notation "Xbar" => (pullback b (j ≫ c) : Scheme)
local notation "pC" => pullback.snd b c
local notation "pX" => pullback.snd b (j ≫ c)
local notation "cbar" => pullback.fst b c
local notation "jbar" => coefficientModelMap b c j
local notation "q" => ((jbar) ≫ (cbar))
local notation "L" => Scheme.functionField Xbar

/-- The original proper projection preserves the same generic source and
the same field map supplied by the original marked open projection. -/
theorem TameGenericMarking.originalProperProjection_generic_source
    (M : TameGenericMarking k κ (j ≫ c)) :
    ((Xbar).fromSpecStalk (genericPoint Xbar) ≫ (jbar)) ≫ (pC) =
      Spec.map (CommRingCat.ofHom ((pX).denseFieldMap
        (TameGenericMarking.projection_denseRange k κ (j ≫ c) M))) ≫
          (X.fromSpecStalk (genericPoint X) ≫ j) := by
  calc
    ((Xbar).fromSpecStalk (genericPoint Xbar) ≫ (jbar)) ≫ (pC) =
        (Xbar).fromSpecStalk (genericPoint Xbar) ≫ ((jbar) ≫ (pC)) :=
      Category.assoc _ _ _
    _ = (Xbar).fromSpecStalk (genericPoint Xbar) ≫ ((pX) ≫ j) :=
      congrArg (fun t : Xbar ⟶ C => (Xbar).fromSpecStalk (genericPoint Xbar) ≫ t)
        (originalGeometricOpen_projection k κ c j)
    _ = ((Xbar).fromSpecStalk (genericPoint Xbar) ≫ (pX)) ≫ j :=
      (Category.assoc _ _ _).symm
    _ = (Spec.map (CommRingCat.ofHom ((pX).denseFieldMap
          (TameGenericMarking.projection_denseRange k κ (j ≫ c) M))) ≫
            X.fromSpecStalk (genericPoint X)) ≫ j :=
      congrArg (fun t : Spec (.of L) ⟶ X => t ≫ j)
        (Spec_functionFieldMap_fromSpecStalk (pX)
          (TameGenericMarking.projection_denseRange k κ (j ≫ c) M)).symm
    _ = Spec.map (CommRingCat.ofHom ((pX).denseFieldMap
          (TameGenericMarking.projection_denseRange k κ (j ≫ c) M))) ≫
            (X.fromSpecStalk (genericPoint X) ≫ j) := Category.assoc _ _ _

variable [IsProper c] [SmoothOfRelativeDimension 1 c] [Algebra.IsAlgebraic k κ]

/-- Each place of the original geometric model restricts to the original
source place at its actual image point. Algebraicity, rather than finiteness,
of the prescribed constants supplies the closed image internally. -/
theorem TameGenericMarking.originalGeometricModel_place_restrict
    (M : TameGenericMarking k κ (j ≫ c)) (y : closedPoints Cbar) :
    let _ : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra k L := ((algebraMap κ L).comp (algebraMap k κ)).toAlgebra
    let hdense : DenseRange (pX) :=
      TameGenericMarking.projection_denseRange k κ (j ≫ c) M
    let _ : Algebra X.functionField L := (pX).functionFieldAlgebraOfDenseRange hdense
    let hsq : IsPullback (pX) (q) (j ≫ c) b := by
      rw [originalGeometricOpen_structure k κ c j]
      exact (IsPullback.of_hasPullback b (j ≫ c)).flip
    let _ : IsScalarTower k κ L := IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower k X.functionField L :=
      IsScalarTower.of_algebraMap_eq (fun a =>
        (functionFieldMap_constantPullback_commutes (j ≫ c) (pX) (q) hsq hdense a).symm)
    let _ : Algebra.IsIntegral X.functionField L :=
      (constantPullback_functionField_isIntegral_and_adjoin
        (j ≫ c) (pX) (q) hsq hdense).1
    ∃ x : closedPoints C, x.val = (pC) y.val ∧
      (((originalGeometricOpenPairModel k κ c j).placeOfPoint y).forgetConstants
        (K := k)).restrict X.functionField = openSourcePlaceEquiv c j x := by
  intro properIntegral originalAlgebra groundAlgebra hdense fieldAlgebra hsq
    coefficientTower originalTower fieldIntegral
  have hbase : IsIntegralHom b :=
    IsIntegralHom.SpecMap_iff.mpr (Algebra.IsIntegral.isIntegral (R := k))
  have hprojection : IsIntegralHom (pC) :=
    inferInstanceAs (IsIntegralHom (pullback.snd b c))
  have hx : (pC) y.val ∈ closedPoints C := mem_closedPoints_iff.mpr (by
    simpa only [Set.image_singleton] using
      (pC).isClosedMap {y.val} (mem_closedPoints_iff.mp y.property))
  let x : closedPoints C := ⟨(pC) y.val, hx⟩
  let p₀ : Spec (.of X.functionField) ⟶ C := X.fromSpecStalk (genericPoint X) ≫ j
  have hp₀ : p₀ ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) :=
    (Category.assoc (X.fromSpecStalk (genericPoint X)) j c).trans
      (fromSpecStalk_genericPoint_comp_base (j ≫ c))
  let pgeo : Spec (.of L) ⟶ Cbar :=
    (Xbar).fromSpecStalk (genericPoint Xbar) ≫ (jbar)
  have hpgeo : pgeo ≫ (cbar) = Spec.map (CommRingCat.ofHom (algebraMap κ L)) :=
    (Category.assoc ((Xbar).fromSpecStalk (genericPoint Xbar)) (jbar) (cbar)).trans
      (fromSpecStalk_genericPoint_comp_base (q))
  have hsource : pgeo ≫ (pC) =
      Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫ p₀ :=
    TameGenericMarking.originalProperProjection_generic_source k κ c j M
  have hmodel : (originalGeometricOpenPairModel k κ c j).placeOfPoint y =
      closedPointSourcePlace (cbar) pgeo hpgeo y :=
    literalOpenPairModel_placeOfPoint (cbar) (jbar) y
  refine ⟨x, rfl, ?_⟩
  change (((originalGeometricOpenPairModel k κ c j).placeOfPoint y).forgetConstants
    (K := k)).restrict X.functionField = closedPointSourcePlace c p₀ hp₀ x
  rw [hmodel]
  exact (closedPointSourcePlace_restrict_forgetBothConstants_of_closed
    c (cbar) p₀ hp₀ pgeo hpgeo (pC) hsource y hx).trans (Place.ext rfl)

section OriginalPlaceRestriction

open AnabelianGeometry.FiniteField

variable [IsAlgClosed κ] [IsSepClosure k κ]

/-- Restrict a place of the original geometric chart through the actual
function-field map supplied by the same generic marking. -/
noncomputable def TameGenericMarking.originalGeometricPlaceRestrict
    (M : TameGenericMarking k κ (j ≫ c)) :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    Place κ L → Place k X.functionField := by
  intro originalAlgebra
  let : Algebra k L := ((algebraMap κ L).comp (algebraMap k κ)).toAlgebra
  let hdense := TameGenericMarking.projection_denseRange k κ (j ≫ c) M
  let : Algebra X.functionField L := (pX).functionFieldAlgebraOfDenseRange hdense
  have hsq : IsPullback (pX) (q) (j ≫ c) b := by
    rw [originalGeometricOpen_structure k κ c j]
    exact (IsPullback.of_hasPullback b (j ≫ c)).flip
  have : IsScalarTower k κ L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k X.functionField L :=
    IsScalarTower.of_algebraMap_eq (fun a =>
      (functionFieldMap_constantPullback_commutes (j ≫ c) (pX) (q) hsq hdense a).symm)
  have : Algebra.IsIntegral X.functionField L :=
    (constantPullback_functionField_isIntegral_and_adjoin
      (j ≫ c) (pX) (q) hsq hdense).1
  exact fun W => (W.forgetConstants (K := k)).restrict X.functionField

omit [IsProper c] [SmoothOfRelativeDimension 1 c] [IsAlgClosed κ] [IsSepClosure k κ] in
/-- The restriction retains the literal original valuation-ring comap. -/
theorem TameGenericMarking.originalGeometricPlaceRestrict_toValuationSubring
    (M : TameGenericMarking k κ (j ≫ c)) :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ W : Place κ L,
    (TameGenericMarking.originalGeometricPlaceRestrict k κ c j M W).toValuationSubring =
      W.toValuationSubring.comap ((pX).denseFieldMap
        (TameGenericMarking.projection_denseRange k κ (j ≫ c) M)) := by
  intro originalAlgebra W
  rfl

omit [IsAlgClosed κ] [IsSepClosure k κ] in
/-- The actual open-pair projection preserves and reflects boundary
membership at every original geometric place. -/
theorem TameGenericMarking.originalGeometricPlaceRestrict_boundary_iff
    (M : TameGenericMarking k κ (j ≫ c)) :
    let _ : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ W : Place κ L,
    TameGenericMarking.originalGeometricPlaceRestrict k κ c j M W ∈
        openSourceBoundaryPlaces c j ↔
      W ∈ (originalGeometricOpenPairModel k κ c j).openBoundaryPlaces (jbar) := by
  intro properIntegral originalAlgebra W
  let : Algebra k L := ((algebraMap κ L).comp (algebraMap k κ)).toAlgebra
  let hdense := TameGenericMarking.projection_denseRange k κ (j ≫ c) M
  let : Algebra X.functionField L := (pX).functionFieldAlgebraOfDenseRange hdense
  have hsq : IsPullback (pX) (q) (j ≫ c) b := by
    rw [originalGeometricOpen_structure k κ c j]
    exact (IsPullback.of_hasPullback b (j ≫ c)).flip
  have : IsScalarTower k κ L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k X.functionField L :=
    IsScalarTower.of_algebraMap_eq (fun a =>
      (functionFieldMap_constantPullback_commutes (j ≫ c) (pX) (q) hsq hdense a).symm)
  have : Algebra.IsIntegral X.functionField L :=
    (constantPullback_functionField_isIntegral_and_adjoin
      (j ≫ c) (pX) (q) hsq hdense).1
  let model := originalGeometricOpenPairModel k κ c j
  let y : closedPoints Cbar := model.placeEquiv.symm W
  have hy : model.placeOfPoint y = W :=
    (model.placeEquiv_apply y).symm.trans (model.placeEquiv.apply_symm_apply W)
  obtain ⟨x, hx, hrestriction⟩ :=
    TameGenericMarking.originalGeometricModel_place_restrict k κ c j M y
  have hplace : TameGenericMarking.originalGeometricPlaceRestrict k κ c j M W =
      openSourcePlaceEquiv c j x := by
    apply Place.ext
    exact (TameGenericMarking.originalGeometricPlaceRestrict_toValuationSubring
      k κ c j M W).trans
      ((congrArg (fun v : Place κ L => v.toValuationSubring.comap
        (algebraMap X.functionField L)) hy).symm.trans
          (congrArg Place.toValuationSubring hrestriction))
  have hboundary : openSourcePlaceEquiv c j x ∈ openSourceBoundaryPlaces c j ↔
      x.val ∉ Set.range j := openSourcePlaceEquiv_mem_boundary_iff c j x
  have hcenter : x.val ∉ Set.range j ↔ y.val ∉ Set.range (jbar) := by
    rw [hx, range_originalGeometricOpen k κ c j]
    exact Iff.rfl
  exact (Iff.of_eq (congrArg
    (fun v : Place k X.functionField => v ∈ openSourceBoundaryPlaces c j) hplace)).trans
      (hboundary.trans hcenter)

omit [IsProper c] [SmoothOfRelativeDimension 1 c] [IsAlgClosed κ] in
/-- Every original arithmetic place has a place above it in the actual
geometric chart. Generation and full constants are supplied by the original
geometrically integral open curve. -/
theorem TameGenericMarking.originalGeometricPlaceRestrict_surjective
    (M : TameGenericMarking k κ (j ≫ c)) :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    Function.Surjective (TameGenericMarking.originalGeometricPlaceRestrict k κ c j M) := by
  intro originalAlgebra
  let : Algebra k L := ((algebraMap κ L).comp (algebraMap k κ)).toAlgebra
  let hdense := TameGenericMarking.projection_denseRange k κ (j ≫ c) M
  let : Algebra X.functionField L := (pX).functionFieldAlgebraOfDenseRange hdense
  have hsq : IsPullback (pX) (q) (j ≫ c) b := by
    rw [originalGeometricOpen_structure k κ c j]
    exact (IsPullback.of_hasPullback b (j ≫ c)).flip
  have : IsScalarTower k κ L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k X.functionField L :=
    IsScalarTower.of_algebraMap_eq (fun a =>
      (functionFieldMap_constantPullback_commutes (j ≫ c) (pX) (q) hsq hdense a).symm)
  have hgen := constantPullback_functionField_isIntegral_and_adjoin
    (j ≫ c) (pX) (q) hsq hdense
  have : Algebra.IsIntegral X.functionField L := hgen.1
  have : GeometricallyIntegral (j ≫ c) :=
    GeometricallyIntegral.comp_of_isOpenImmersion j c
  have hconst : ∀ a : X.functionField, IsAlgebraic k a →
      a ∈ (algebraMap k X.functionField).range :=
    GeometricallyIntegral.genericFieldSource_fullConstants (j ≫ c)
      (X.fromSpecStalk (genericPoint X)) (fromSpecStalk_genericPoint_comp_base (j ≫ c))
  intro v
  obtain ⟨W, hW⟩ := Place.exists_forgetConstants_restrict_eq_of_isConstantFieldExtension
    (K := k) (K' := κ) (F := X.functionField) (F' := L) (M := X.functionField)
    hgen.2 hconst v
  refine ⟨W, Place.ext ?_⟩
  exact (TameGenericMarking.originalGeometricPlaceRestrict_toValuationSubring
    k κ c j M W).trans (congrArg Place.toValuationSubring hW)

end OriginalPlaceRestriction

end EtaleFundamentalGroups.Tame
