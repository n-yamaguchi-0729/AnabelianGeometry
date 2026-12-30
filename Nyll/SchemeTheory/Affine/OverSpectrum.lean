/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.AffineAnd
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Nyll.SchemeTheory.Affine.HomGlobalSections

/-!
# Affine schemes over a spectrum and their section algebras

Global sections and spectrum give inverse equivalences on the morphism-property
subcategories over `Spec R` and under `R`. The global-sections functor uses the
structure map induced by the original scheme morphism. Pullback along a map of
spectra becomes pushout along the original ring homomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- The two projections of an affine pullback over a spectrum exhibit the
section ring as a pushout over the original base ring. -/
theorem isPushout_specPullbackAppTop {X : Scheme.{u}} {R S : CommRingCat.{u}}
    [IsAffine X] (a : X ⟶ Spec R) (f : R ⟶ S) :
    IsPushout ((Scheme.ΓSpecIso R).inv ≫ a.appTop) f
      (pullback.fst a (Spec.map f)).appTop
      ((Scheme.ΓSpecIso S).inv ≫ (pullback.snd a (Spec.map f)).appTop) := by
  have h := isPushout_appTop_of_isPullback (IsPullback.of_hasPullback a (Spec.map f))
  refine h.of_iso' (Scheme.ΓSpecIso R).symm (Iso.refl _)
    (Scheme.ΓSpecIso S).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).symm
  · exact (Scheme.ΓSpecIso_inv_naturality f).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.comp_id _).symm

namespace AffineAnd

open MorphismProperty

variable {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
variable (P : MorphismProperty Scheme.{u}) [hP : HasAffineProperty P (affineAnd Q)]

include hP in
/-- An object over a spectrum satisfying an affine morphism property has affine source. -/
theorem isAffine_source_overSpec {R : CommRingCat.{u}} (A : P.Over ⊤ (Spec R)) :
    IsAffine A.left := by
  let a : A.left ⟶ Spec R := A.hom
  have ha : affineAnd Q a :=
    (HasAffineProperty.iff_of_isAffine (P := P) (f := a)).mp A.prop
  exact ((affineAnd_apply Q a).mp ha).1

/-- The section ring of an affine scheme over `Spec R`, regarded as a ring under `R`. -/
def overSpecSections (hQ : RingHom.RespectsIso Q) (R : CommRingCat.{u}) :
    (P.Over ⊤ (Spec R))ᵒᵖ ⥤ (RingHom.toMorphismProperty Q).Under ⊤ R where
  obj A := by
    let a : A.unop.left ⟶ Spec R := A.unop.hom
    let e := Scheme.ΓSpecIso R
    refine MorphismProperty.Under.mk ⊤ (e.inv ≫ a.appTop) ?_
    change Q (a.appTop.hom.comp e.inv.hom)
    have hA : affineAnd Q a :=
      (HasAffineProperty.iff_of_isAffine (P := P) (f := a)).mp A.unop.prop
    exact (hQ.cancel_left_isIso e.inv a.appTop).mpr ((affineAnd_apply Q a).mp hA).2
  map {A B} g := MorphismProperty.Under.homMk g.unop.left.appTop (by
    change ((Scheme.ΓSpecIso R).inv ≫ A.unop.hom.appTop) ≫ g.unop.left.appTop =
      (Scheme.ΓSpecIso R).inv ≫ B.unop.hom.appTop
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, MorphismProperty.Over.w g.unop])
  map_id _ := by
    apply MorphismProperty.Under.Hom.ext
    exact Scheme.Hom.id_appTop
  map_comp g h := by
    apply MorphismProperty.Under.Hom.ext
    exact Scheme.Hom.comp_appTop h.unop.left g.unop.left

/-- Taking spectra of rings under `R` yields affine schemes over `Spec R`.
Arrows are reversed by spectrum. -/
def underRingSpectrum (hQ : RingHom.RespectsIso Q) (R : CommRingCat.{u}) :
    (RingHom.toMorphismProperty Q).Under ⊤ R ⥤ (P.Over ⊤ (Spec R))ᵒᵖ where
  obj A := Opposite.op <| MorphismProperty.Over.mk ⊤ (Spec.map A.hom)
    ((HasAffineProperty.SpecMap_iff_of_affineAnd
      (inferInstance : HasAffineProperty P (affineAnd Q)) hQ A.hom).mpr A.prop)
  map {A B} g := (MorphismProperty.Over.homMk (Spec.map g.right) (by
    change Spec.map g.right ≫ Spec.map A.hom = Spec.map B.hom
    rw [← Spec.map_comp, MorphismProperty.Under.w g])).op
  map_id _ := by
    apply Quiver.Hom.unop_inj
    apply MorphismProperty.Over.Hom.ext
    exact Spec.map_id _
  map_comp g h := by
    apply Quiver.Hom.unop_inj
    apply MorphismProperty.Over.Hom.ext
    exact Spec.map_comp g.right h.right

/-- Global sections and spectrum give inverse equivalences between affine schemes
with property `P` over `Spec R` and ring maps with property `Q` under `R`. -/
def overSpecEquivUnder (hQ : RingHom.RespectsIso Q) (R : CommRingCat.{u}) :
    (P.Over ⊤ (Spec R))ᵒᵖ ≌ (RingHom.toMorphismProperty Q).Under ⊤ R := by
  let sections := overSpecSections P hQ R
  let spectrum := underRingSpectrum P hQ R
  let unitInv : sections ⋙ spectrum ≅ 𝟭 _ := NatIso.ofComponents
    (fun A ↦ by
      have : IsAffine A.unop.left := isAffine_source_overSpec P A.unop
      let a : A.unop.left ⟶ Spec R := A.unop.hom
      refine (MorphismProperty.Over.isoMk (A := A.unop)
        (B := (spectrum.obj (sections.obj A)).unop) A.unop.left.isoSpec ?_).op
      change A.unop.left.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ a.appTop) = a
      apply Scheme.Hom.appTop_bijective_of_isAffine.injective
      change (Spec.map ((Scheme.ΓSpecIso R).inv ≫ a.appTop)).appTop ≫
        A.unop.left.isoSpec.hom.appTop = a.appTop
      rw [Scheme.isoSpec, asIso_hom, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality,
        Iso.hom_inv_id_assoc])
    (fun {A B} g ↦ by
      have : IsAffine A.unop.left := isAffine_source_overSpec P A.unop
      have : IsAffine B.unop.left := isAffine_source_overSpec P B.unop
      apply Quiver.Hom.unop_inj
      apply MorphismProperty.Over.Hom.ext
      exact Scheme.isoSpec_hom_naturality g.unop.left)
  let counit : spectrum ⋙ sections ≅ 𝟭 _ := NatIso.ofComponents
    (fun A ↦ MorphismProperty.Under.isoMk (Scheme.ΓSpecIso A.right) (by
      change ((Scheme.ΓSpecIso R).inv ≫ (Spec.map A.hom).appTop) ≫
        (Scheme.ΓSpecIso A.right).hom = A.hom
      rw [Category.assoc, Scheme.ΓSpecIso_naturality]
      exact Iso.inv_hom_id_assoc (Scheme.ΓSpecIso R) A.hom))
    (fun g ↦ by
      apply MorphismProperty.Under.Hom.ext
      exact Scheme.ΓSpecIso_naturality g.right)
  exact CategoryTheory.Equivalence.mk sections spectrum unitInv.symm counit

/-- Under the affine sections equivalence, pullback along `Spec.map f` is ring
pushout along `f`. The comparison is induced by the actual pullback projections. -/
def overSpecEquivUnderCompPushoutIso [P.IsStableUnderBaseChange]
    (hQ : RingHom.RespectsIso Q) {R S : CommRingCat.{u}} (f : R ⟶ S)
    [(RingHom.toMorphismProperty Q).IsStableUnderCobaseChange] :
    (overSpecEquivUnder P hQ R).functor ⋙
      MorphismProperty.Under.pushout (RingHom.toMorphismProperty Q) ⊤ f ≅
      (MorphismProperty.Over.pullback P ⊤ (Spec.map f)).op ⋙
        (overSpecEquivUnder P hQ S).functor := by
  let sectionsR := overSpecSections P hQ R
  let sectionsS := overSpecSections P hQ S
  let baseChange := MorphismProperty.Over.pullback P ⊤ (Spec.map f)
  let hSquare (A : (P.Over ⊤ (Spec R))ᵒᵖ) :
      IsPushout (sectionsR.obj A).hom f
        (pullback.fst A.unop.hom (Spec.map f)).appTop
        (sectionsS.obj (baseChange.op.obj A)).hom := by
    have : IsAffine A.unop.left := isAffine_source_overSpec P A.unop
    let a : A.unop.left ⟶ Spec R := A.unop.hom
    exact isPushout_specPullbackAppTop a f
  refine NatIso.ofComponents (fun A ↦
    MorphismProperty.Under.isoMk (hSquare A).isoPushout.symm
      (hSquare A).inr_isoPushout_inv) ?_
  intro A B g
  apply MorphismProperty.Under.Hom.ext
  let m := (baseChange.map g.unop).left
  change ((MorphismProperty.Under.pushout (RingHom.toMorphismProperty Q) ⊤ f).map
    (sectionsR.map g)).right ≫ (hSquare B).isoPushout.inv =
      (hSquare A).isoPushout.inv ≫ m.appTop
  have hfst : m ≫ pullback.fst A.unop.hom (Spec.map f) =
      pullback.fst B.unop.hom (Spec.map f) ≫ g.unop.left :=
    pullback.lift_fst _ _ _
  have hsnd : m ≫ pullback.snd A.unop.hom (Spec.map f) =
      pullback.snd B.unop.hom (Spec.map f) :=
    pullback.lift_snd _ _ _
  apply pushout.hom_ext
  · erw [MorphismProperty.Under.pushout_map_right, pushout.inl_desc_assoc, Category.assoc,
      (hSquare A).inl_isoPushout_inv_assoc, (hSquare B).inl_isoPushout_inv]
    exact (congrArg Scheme.Hom.appTop hfst).symm
  · erw [MorphismProperty.Under.pushout_map_right, pushout.inr_desc_assoc,
      (hSquare A).inr_isoPushout_inv_assoc, (hSquare B).inr_isoPushout_inv]
    change (Scheme.ΓSpecIso S).inv ≫ (pullback.snd B.unop.hom (Spec.map f)).appTop =
      ((Scheme.ΓSpecIso S).inv ≫ (pullback.snd A.unop.hom (Spec.map f)).appTop) ≫ m.appTop
    erw [Category.assoc, ← Scheme.Hom.comp_appTop, hsnd]
    rfl

end AffineAnd

end AlgebraicGeometry
