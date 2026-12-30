/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
import Nyll.SchemeTheory.FunctionFields.ScalarFunctoriality
import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality

/-! # Change of scheme for a model with fixed field coordinates -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

noncomputable section

namespace AlgebraicCurve

section Generic

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- Use the inverse open immersion so that coordinates move from X to Y. -/
def functionFieldIsoOfIso (e : X ≅ Y) : X.functionField ≃+* Y.functionField :=
  e.inv.functionFieldRingEquivOfIsOpenImmersion

/-- The induced homomorphism of function fields. -/
def functionFieldHomOfIso (e : X ≅ Y) : X.functionField ⟶ Y.functionField :=
  (functionFieldIsoOfIso e).toCommRingCatIso.hom

instance isIso_functionFieldHomOfIso (e : X ≅ Y) : IsIso (functionFieldHomOfIso e) :=
  inferInstanceAs (IsIso (functionFieldIsoOfIso e).toCommRingCatIso.hom)

theorem inv_base_genericPoint (e : X ≅ Y) : e.inv.base (genericPoint Y) = genericPoint X :=
  e.inv.map_genericPoint_of_denseRange e.inv.denseRange_of_isOpenImmersion

theorem hom_base_genericPoint (e : X ≅ Y) : e.hom.base (genericPoint X) = genericPoint Y :=
  e.hom.map_genericPoint_of_denseRange e.hom.denseRange_of_isOpenImmersion

theorem ofHom_functionFieldIsoOfIso (e : X ≅ Y) :
    CommRingCat.ofHom (functionFieldIsoOfIso e).toRingHom = functionFieldHomOfIso e := rfl

theorem fromSpecStalk_comp_inv_eq_specMap_functionFieldIsoOfIso (e : X ≅ Y) :
    Y.fromSpecStalk (genericPoint Y) ≫ e.inv =
      Spec.map (CommRingCat.ofHom (functionFieldIsoOfIso e).toRingHom) ≫ X.fromSpecStalk
        (genericPoint X) :=
  (EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk e.inv
    e.inv.denseRange_of_isOpenImmersion).symm

theorem fromSpecStalk_eq_specMap_functionFieldIsoOfIso_comp_hom (e : X ≅ Y) :
    Y.fromSpecStalk (genericPoint Y) =
      Spec.map (CommRingCat.ofHom (functionFieldIsoOfIso e).toRingHom) ≫ X.fromSpecStalk
        (genericPoint X) ≫ e.hom := by
  apply (cancel_mono e.inv).mp
  rw [Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]
  exact fromSpecStalk_comp_inv_eq_specMap_functionFieldIsoOfIso e

theorem germ_comp_functionFieldHomOfIso (e : X ≅ Y) :
    X.presheaf.germ (⊤ : X.Opens) (genericPoint X) (Set.mem_univ _) ≫ functionFieldHomOfIso e =
      e.inv.appTop ≫ Y.presheaf.germ (⊤ : Y.Opens) (genericPoint Y) (Set.mem_univ _) := by
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun a => e.inv.functionFieldMap_germ
    e.inv.denseRange_of_isOpenImmersion ⊤ trivial trivial a)

theorem functionFieldIsoOfIso_algebraMap_stalk (e : X ≅ Y) (y : Y) (s : X.presheaf.stalk
  (e.inv.base y)) :
    functionFieldIsoOfIso e (algebraMap (X.presheaf.stalk (e.inv.base y)) X.functionField s) =
      algebraMap (Y.presheaf.stalk y) Y.functionField (e.inv.stalkMap y s) :=
  e.inv.functionFieldMap_algebraMap_stalk e.inv.denseRange_of_isOpenImmersion y s

theorem stalkToFunctionField_comp_functionFieldHomOfIso (e : X ≅ Y) (y : Y) :
    X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ (e.inv.base y))) ≫
        functionFieldHomOfIso e =
      e.inv.stalkMap y ≫ Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes
        (Set.mem_univ y)) :=
  CommRingCat.hom_ext (RingHom.ext (functionFieldIsoOfIso_algebraMap_stalk e y))

theorem functionFieldIsoOfIso_baseToFunctionField {K : Type u} [Field K]
    (cX : X ⟶ Spec (CommRingCat.of K)) (cY : Y ⟶ Spec (CommRingCat.of K)) (e : X ≅ Y) (he : e.hom ≫
      cY = cX) (a : K) :
    functionFieldIsoOfIso e (baseToFunctionField cX a) = baseToFunctionField cY a := by
  have eq := Scheme.Hom.functionFieldMap_baseToFunctionField cX e.inv
    e.inv.denseRange_of_isOpenImmersion a
  have h : e.inv ≫ cX = cY := by rw [← he, e.inv_hom_id_assoc]
  rw [h] at eq
  exact eq

end Generic

namespace CurveModel

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]

/-- An isomorphism preserves and reflects closed points. -/
theorem closed_iff {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (x : X) :
    x ∈ closedPoints X ↔ f x ∈ closedPoints Y := by
  change IsClosed ({x} : Set X) ↔ IsClosed ({f.homeomorph x} : Set Y)
  rw [← Set.image_singleton]
  exact f.homeomorph.isClosed_image.symm

theorem mem_closedPoints_of_iso {Z W : Scheme.{u}} (f : Z ⟶ W) [IsIso f] {z : Z}
    (hz : z ∈ closedPoints Z) : f.base z ∈ closedPoints W :=
  (closed_iff f z).mp hz

/-- Change closed-point coordinates by restricting the inverse homeomorphism. -/
def closedPointsEquivOfIso {X Y : Scheme.{u}} (e : X ≅ Y) : closedPoints Y ≃ closedPoints X :=
  (Scheme.homeoOfIso e).symm.toEquiv.subtypeEquiv (closed_iff e.inv)

@[simp] theorem closedPointsEquivOfIso_apply_coe {X Y : Scheme.{u}} (e : X ≅ Y)
    (y : closedPoints Y) : (closedPointsEquivOfIso e y).val = e.inv y.val := rfl

private theorem coordinate_mem {R F E : Type*} [CommRing R] [Field F] [Field E]
    (g : R →+* E) (e : F ≃+* E) (z : F) :
    z ∈ (e.symm.toRingHom.comp g).range ↔ e z ∈ g.range := by
  rw [RingHom.mem_range, RingHom.mem_range]
  exact exists_congr fun _ => e.symm_apply_eq

section Transport

variable (Mdl : CurveModel K L) {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K)) (e : Mdl.C ≅ C)
  (he : e.hom ≫ c = Mdl.toBase)

include he in
private theorem toBase_eq : c = e.inv ≫ Mdl.toBase := by rw [← he, e.inv_hom_id_assoc]
include Mdl e in
/-- Integrality transports along the given scheme isomorphism. -/
theorem isIntegral_of_iso : IsIntegral C := IsIntegral.of_isIso e.hom
include he in
/-- Properness transports along the compatible scheme isomorphism. -/
theorem isProper_of_iso : IsProper c := by
  apply (MorphismProperty.cancel_left_of_respectsIso @IsProper e.hom c).mp
  rw [he]
  exact Mdl.isProper
include he in
/-- Relative smoothness transports along the compatible scheme isomorphism. -/
theorem smooth_of_iso : SmoothOfRelativeDimension 1 c := by
  rw [toBase_eq Mdl c e he]
  exact smoothOfRelativeDimension_comp 0 1 e.inv Mdl.toBase

/-- The transported function-field equivalence identifies the corresponding local rings. -/
theorem range_stalk_eq_of_iso (x : closedPoints C) :
    let := isIntegral_of_iso Mdl e
    (((Mdl.ffEquiv.trans (functionFieldIsoOfIso e)).symm : C.functionField ≃+* L).toRingHom.comp
        (algebraMap (C.presheaf.stalk x.val) C.functionField)).range =
      (Mdl.placeOfPoint (closedPointsEquivOfIso e x)).toValuationSubring.toSubring := by
  intro integral
  rw [← Mdl.range_stalk_eq]
  apply SetLike.ext
  intro z
  rw [coordinate_mem, coordinate_mem, RingEquiv.trans_apply]
  exact e.inv.functionFieldMap_mem_stalk_range_iff_of_isOpenImmersion
    e.inv.denseRange_of_isOpenImmersion x.val (Mdl.ffEquiv z)

/-- Transport of a curve model along a compatible scheme isomorphism. -/
def transport : CurveModel K L := by
  have : IsIntegral C := isIntegral_of_iso Mdl e
  have : IsProper c := isProper_of_iso Mdl c e he
  have : SmoothOfRelativeDimension 1 c := smooth_of_iso Mdl c e he
  refine ofCoordinates c (Mdl.ffEquiv.trans (functionFieldIsoOfIso e)) ?_
    ((closedPointsEquivOfIso e).trans Mdl.placeEquiv) (range_stalk_eq_of_iso Mdl e)
  intro a
  rw [RingEquiv.trans_apply, Mdl.ffEquiv_algebraMap]
  exact functionFieldIsoOfIso_baseToFunctionField Mdl.toBase c e he a

@[simp] theorem transport_C : (Mdl.transport c e he).C = C := rfl

@[simp] theorem transport_toBase : (Mdl.transport c e he).toBase = c := rfl

theorem transport_ffEquiv :
    (Mdl.transport c e he).ffEquiv =
      (let _ : IsIntegral C :=
        isIntegral_of_iso Mdl e; Mdl.ffEquiv.trans (functionFieldIsoOfIso e)) := rfl

theorem transport_pointEquivPlace [IsAlgClosed K]
    (x : {q : Spec (CommRingCat.of K) ⟶ C // q ≫ c = 𝟙 _}) :
    (Mdl.transport c e he).pointEquivPlace x =
      Mdl.pointEquivPlace ⟨x.val ≫ e.inv, by rw [Category.assoc, ← toBase_eq Mdl c e he,
        x.property]⟩ := by
  have : IsProper c := isProper_of_iso Mdl c e he
  let y := (⟨x.val ≫ e.inv, by rw [Category.assoc, ← toBase_eq Mdl c e he, x.property]⟩ :
    {q : Spec (.of K) ⟶ Mdl.C // q ≫ Mdl.toBase = 𝟙 _})
  have h : closedPointsEquivOfIso e (pointEquivClosedPoint c x) =
      pointEquivClosedPoint Mdl.toBase y :=
    Subtype.ext (Scheme.Hom.comp_apply x.val e.inv (IsLocalRing.closedPoint K)).symm
  exact congrArg Mdl.placeOfPoint h

end Transport

end CurveModel

end AlgebraicCurve

end
