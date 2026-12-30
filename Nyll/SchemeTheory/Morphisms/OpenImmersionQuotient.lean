/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.QuotientBaseChange
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import StacksFrontier.AlgebraicGeometry.Flatness.QuotientBaseChange

/-!
# Open immersions after quotient base change

The literal map `R / I → S / I S` is the base change of a ring map `R → S`.
Stacks supplies the quotient pushout and its pullback on spectra.
The latter preserves open immersions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CommRingCat

/-- The map from a surjective quotient to the ring obtained by extending the kernel. -/
noncomputable def quotientPushoutMap {R T C : Type u} [CommRing R] [CommRing T] [CommRing C]
    (π : R →+* T) (hπ : Function.Surjective π) (c : R →+* C) :
    T →+* C ⧸ (RingHom.ker π).map c :=
  (Ideal.quotientMap (I := RingHom.ker π) ((RingHom.ker π).map c) c Ideal.le_comap_map).comp
    (RingHom.quotientKerEquivOfSurjective hπ).symm.toRingHom

theorem quotientPushoutMap_apply {R T C : Type u} [CommRing R] [CommRing T] [CommRing C]
    (π : R →+* T) (hπ : Function.Surjective π) (c : R →+* C) (x : R) :
    quotientPushoutMap π hπ c (π x) = Ideal.Quotient.mk _ (c x) := by
  change Ideal.quotientMap ((RingHom.ker π).map c) c Ideal.le_comap_map
    ((RingHom.quotientKerEquivOfSurjective hπ).symm (π x)) = _
  rw [RingHom.quotientKerEquivOfSurjective_symm_apply, Ideal.quotientMap_mk]

/-- The canonical quotient square gives a pushout over the original surjection. -/
theorem isPushout_quotientMap_of_surjective {R T C : Type u} [CommRing R] [CommRing T] [CommRing C]
    (π : R →+* T) (hπ : Function.Surjective π) (c : R →+* C) :
    IsPushout (ofHom c) (ofHom π) (ofHom (Ideal.Quotient.mk ((RingHom.ker π).map c)))
      (ofHom (quotientPushoutMap π hπ c)) := by
  let e := RingHom.quotientKerEquivOfSurjective hπ
  refine (Stacks.Flatness.isPushout_quotient (ofHom c) (RingHom.ker π)).of_iso
    (Iso.refl _) (Iso.refl _) e.toCommRingCatIso (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    ext x
    exact RingHom.quotientKerEquivOfSurjective_apply_mk hπ x
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    ext x
    change Ideal.quotientMap _ c Ideal.le_comap_map x =
      Ideal.quotientMap _ c Ideal.le_comap_map (e.symm (e x))
    rw [e.symm_apply_apply]

end CommRingCat

namespace AlgebraicGeometry

/-- An open immersion stays open after identifying the extended ideal with a chosen ideal. -/
theorem isOpenImmersion_SpecMap_quotientMap_of_map_eq
    {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (I : Ideal R) (J : Ideal S) (hJ : I.map f = J)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Ideal.quotientMap J f (hJ ▸ Ideal.le_comap_map)))) := by
  subst J
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (Stacks.Flatness.isPullback_SpecMap_quotient (CommRingCat.ofHom f) I) inferInstance

/-- Reduction by an ideal in a common scalar ring preserves an open immersion
for the canonical quotient-base algebra map. -/
theorem isOpenImmersion_SpecMap_quotientBaseChange
    {R : Type v} {A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (I : Ideal R)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (f.quotientBaseChange I).toRingHom)) :=
  isOpenImmersion_SpecMap_quotientMap_of_map_eq f.toRingHom
    (I.map (algebraMap R A)) (I.map (algebraMap R B)) (f.map_extendedIdeal I)

end AlgebraicGeometry
