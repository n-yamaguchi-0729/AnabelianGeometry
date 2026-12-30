/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Flat.TorsionFree
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
import Nyll.AlgebraicCurves.Models.FunctionFields.GermToFunctionFieldAppEq
import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality
import Nyll.SchemeTheory.Normalization.FiniteNormalFormalSplitting
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
import Nyll.SchemeTheory.Morphisms.FiberRank
import StacksFrontier.AlgebraicGeometry.Curves.RationalMapExtension
import StacksFrontier.AlgebraicGeometry.Curves.FlatMorphism
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-! # The finite flat curve map of a function field extension -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

namespace AlgebraicCurve.CurveModel

attribute [local instance] AlgebraicGeometry.IsVariety.toIsIntegral in
private theorem extendGenericMap {K : Type u} [Field K] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [hc : IsCurve K f] [hn : IsNormal X] [hp : IsProperVariety K g]
    (a : Spec X.functionField ⟶ Y) (ha : a ≫ g = X.fromSpecStalk (genericPoint X) ≫ f) :
    ∃ h : X ⟶ Y, h ≫ g = f ∧ X.fromSpecStalk (genericPoint X) ≫ h = a := by
  let r : {r : X.RationalMap Y // r.IsOver f g} :=
    ⟨Scheme.RationalMap.ofFunctionField f g a ha,
      ⟨Scheme.PartialMap.ofFromSpecStalk f g a ha,
        ⟨Scheme.PartialMap.ofFromSpecStalk_comp f g a ha⟩, rfl⟩⟩
  obtain ⟨h, hh⟩ := (@toRationalMap_bijective K _ (Over.mk f) (Over.mk g) hc hn hp).surjective r
  have same : h.left.toRationalMap = Scheme.RationalMap.ofFunctionField f g a ha :=
    congrArg Subtype.val hh
  refine ⟨h.left, Over.w h, ?_⟩
  erw [← Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap h.left]
  change h.left.toRationalMap.fromFunctionField = a
  rw [same, Scheme.RationalMap.fromFunctionField_ofFunctionField]

private theorem genericRank {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsNormalIntegral Y] (π : Y ⟶ X) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    [Algebra X.functionField Y.functionField] [FiniteDimensional X.functionField Y.functionField]
    (sq : Y.fromSpecStalk (genericPoint Y) ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap X.functionField Y.functionField)) ≫
        X.fromSpecStalk (genericPoint X)) (x : X) :
    π.finrank x = Module.finrank X.functionField Y.functionField := by
  have pb := π.isPullback_finiteNormal_generic sq
  refine (π.finrank_eq_genericStalkPullback _ _ pb x).trans ?_
  erw [Scheme.Hom.finrank_SpecMap_algebraMap X.functionField Y.functionField,
    Module.rankAtStalk_eq_finrank_of_free]
  rfl

theorem exists_finite_flat_hom_of_algHom {K : Type u} [Field K]
    {F : Type v} {F' : Type w} [Field F] [Algebra K F] [Field F'] [Algebra K F']
    (M : CurveModel K F) (M' : CurveModel K F')
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hfin : FiniteAlong K φ) :
    ∃ π : M'.C ⟶ M.C,
      π ≫ M.toBase = M'.toBase ∧
      IsFinite π ∧ Flat π ∧ LocallyOfFinitePresentation π ∧
      (∀ x : M.C, π.finrank x = finrankAlong K φ) ∧
      M'.C.fromSpecStalk (genericPoint M'.C) ≫ π =
        Spec.map (CommRingCat.ofHom
          (M'.ffEquiv.toRingHom.comp (φ.toRingHom.comp M.ffEquiv.symm.toRingHom))) ≫
          M.C.fromSpecStalk (genericPoint M.C) ∧
      (∀ y : closedPoints M'.C, ∃ h : π.base y.val ∈ closedPoints M.C,
        M.placeOfPoint ⟨π.base y.val, h⟩ = (M'.placeOfPoint y).restrictAlong φ hφ) ∧
      ∀ π' : M'.C ⟶ M.C,
        M'.C.fromSpecStalk (genericPoint M'.C) ≫ π' =
          M'.C.fromSpecStalk (genericPoint M'.C) ≫ π → π' = π := by
  let θ := M'.ffEquiv.toRingHom.comp (φ.toRingHom.comp M.ffEquiv.symm.toRingHom)
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : Smooth M'.toBase := SmoothOfRelativeDimension.smooth 1 M'.toBase
  have : IsNormalIntegral M'.C := Smooth.isNormalIntegral_of_isIntegral M'.toBase
  have : IsNormal M'.C := IsNormalIntegral.isNormal M'.C
  have : IsNormal M.C := by
    have : IsNormalIntegral M.C := Smooth.isNormalIntegral_of_isIntegral M.toBase
    exact IsNormalIntegral.isNormal M.C
  have : IsCurve K M'.toBase :=
    { toIsIntegral := inferInstance
      topologicalKrullDim_eq_one :=
        topologicalKrullDim_eq_of_smoothOfRelativeDimension M'.toBase 1 }
  have : IsCurve K M.toBase :=
    { toIsIntegral := inferInstance
      topologicalKrullDim_eq_one := topologicalKrullDim_eq_of_smoothOfRelativeDimension M.toBase 1 }
  have : IsProperVariety K M.toBase :=
    (isProperVariety_iff K M.toBase).mpr ⟨inferInstance, M.isProper⟩
  let a := Spec.map (CommRingCat.ofHom θ) ≫ M.C.fromSpecStalk (genericPoint M.C)
  have baseEq : a ≫ M.toBase = M'.C.fromSpecStalk (genericPoint M'.C) ≫ M'.toBase := by
    unfold a
    rw [Category.assoc, fromSpecStalk_genericPoint_comp_base,
      fromSpecStalk_genericPoint_comp_base, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change M'.ffEquiv (φ (M.ffEquiv.symm (baseToFunctionField M.toBase b))) = _
    rw [← M.ffEquiv_algebraMap, RingEquiv.symm_apply_apply, φ.commutes]
    exact M'.ffEquiv_algebraMap b
  obtain ⟨π, base, square⟩ := extendGenericMap M'.toBase M.toBase a baseEq
  obtain ⟨dense, mapEq⟩ := canonicalOfSquare π θ square
  have : IsProper (π ≫ M.toBase) := by rw [base]; infer_instance
  have : IsProper π := IsProper.of_comp π M.toBase
  have closed (y : closedPoints M'.C) : π y.val ∈ closedPoints M.C := by
    apply mem_closedPoints_iff.mpr
    simpa only [Set.image_singleton] using π.isClosedMap {y.val} y.property
  obtain ⟨w⟩ := M'.nonempty_place
  let y := M'.placeEquiv.symm w
  have range : (Set.range π).Nontrivial := by
    refine ⟨_, ⟨y.val, rfl⟩, _, ⟨genericPoint M'.C, rfl⟩, ?_⟩
    rw [π.map_genericPoint_of_denseRange dense]
    exact closed_ne_generic M ⟨_, closed y⟩
  have : IsFinite π := by
    apply isFinite_of_not_constant K M'.toBase M.toBase π base
    rintro ⟨z, constant⟩
    exact (closed_ne_generic M ⟨_, closed y⟩)
      ((constant y.val).trans ((constant (genericPoint M'.C)).symm.trans
        (π.map_genericPoint_of_denseRange dense)))
  have : Flat π := (Flat.iff_flat_stalkMap π).mpr
    (isFlat_of_nonconstant_of_isNormal M'.toBase M.toBase π base range)
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have : LocallyOfFinitePresentation π := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr
    inferInstance
  refine ⟨π, base, inferInstance, inferInstance, inferInstance, ?_, square, ?_, ?_⟩
  · let : Algebra F F' := algebraAlong φ
    have : Module.Finite F F' := hfin
    let : Algebra M.C.functionField M'.C.functionField := θ.toAlgebra
    have degree : Module.finrank M.C.functionField M'.C.functionField = Module.finrank F F' := by
      apply Algebra.finrank_eq_of_equiv_equiv M.ffEquiv.symm M'.ffEquiv.symm
      ext b
      change φ (M.ffEquiv.symm b) = M'.ffEquiv.symm (θ b)
      exact (M'.ffEquiv.symm_apply_apply _).symm
    have : FiniteDimensional M.C.functionField M'.C.functionField :=
      Module.finite_of_finrank_pos (by rw [degree]; exact Module.finrank_pos)
    exact fun x => (genericRank π square x).trans degree
  · intro z
    let x : closedPoints M.C := ⟨_, closed z⟩
    refine ⟨closed z, Place.eq_of_toValuationSubring_le ?_⟩
    intro b hb
    change b ∈ (M.placeOfPoint x).toValuationSubring.toSubring at hb
    rw [← M.range_stalk_eq x] at hb
    obtain ⟨u, rfl⟩ := hb
    change φ (M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk (π z.val)) M.C.functionField u)) ∈
      (M'.placeOfPoint z).toValuationSubring.toSubring
    rw [← M'.range_stalk_eq z]
    refine ⟨π.stalkMap z.val u, ?_⟩
    change M'.ffEquiv.symm (algebraMap _ M'.C.functionField (π.stalkMap z.val u)) = _
    rw [← π.functionFieldMap_algebraMap_stalk dense, mapEq]
    exact M'.ffEquiv.symm_apply_apply _
  · have : M.C.IsSeparated := ⟨by rw [← terminal.comp_from M.toBase]; infer_instance⟩
    have : IsDominant (M'.C.fromSpecStalk (genericPoint M'.C)) :=
      isDominant_fromSpecStalk_genericPoint M'.C
    exact fun _ e => ext_of_isDominant _ e

end AlgebraicCurve.CurveModel
