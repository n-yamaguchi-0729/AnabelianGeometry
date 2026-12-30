/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Affine.FlatBaseChangeAffinization
public import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.Localization

/-!
# Flat base change on sections with the original affine coefficient rings

The scalar maps here are the actual maps from the rings defining the two
affine bases. This comparison is used for residue-field coefficients in
proper-family cohomology, where the original field actions must agree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable [Module.Flat R A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable [QuasiCompact f] [QuasiSeparated f]

/-- Flat base change on global sections as a pushout with the given base
rings, and with the actual scalar and pullback maps. -/
theorem isPushout_specPullbackSections :
    IsPushout (CommRingCat.ofHom (algebraMap R A))
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop)
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R A)))).appTop)
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R A)))).appTop := by
  let g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R A))
  have : Flat g := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  refine (isPushout_pullback_appTop_of_flat f g).flip.of_iso
    (Scheme.ΓSpecIso (CommRingCat.of R))
    (Scheme.ΓSpecIso (CommRingCat.of A)) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R A))
  · rw [Iso.refl_hom, Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [Iso.refl_hom, Iso.hom_inv_id_assoc, Category.comp_id]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The global-section tensor comparison retains the original affine base
ring as scalar owner. -/
def specPullbackSectionsTensorEquiv :
    let : Algebra R Γ(X, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop).hom.toAlgebra
    let : Algebra A Γ(pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap R A))), ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R A)))).appTop).hom.toAlgebra
    A ⊗[R] Γ(X, ⊤) ≃ₐ[A]
      Γ(pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A))), ⊤) := by
  intro hRX hAP
  let e := (CommRingCat.isPushout_tensorProduct R A Γ(X, ⊤)).isoPushout ≪≫
    (isPushout_specPullbackSections (A := A) f).isoPushout.symm
  refine AlgEquiv.ofCommutes e.commRingCatIsoToRingEquiv ?_
  intro a
  change (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ e.hom) a =
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R A)))).appTop) a
  congr 2
  simp only [e, Iso.trans_hom, Iso.symm_hom,
    IsPushout.inl_isoPushout_hom_assoc, IsPushout.inl_isoPushout_inv]

/-- The tensor comparison sends the right factor to the actual restriction
from the source scheme. -/
theorem specPullbackSectionsTensorEquiv_one_tmul :
    let : Algebra R Γ(X, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop).hom.toAlgebra
    let : Algebra A Γ(pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap R A))), ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R A)))).appTop).hom.toAlgebra
    ∀ x : Γ(X, ⊤), specPullbackSectionsTensorEquiv (A := A) f (1 ⊗ₜ[R] x) =
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R A)))).appTop x := by
  intro hRX hAP x
  change (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫
    ((CommRingCat.isPushout_tensorProduct R A Γ(X, ⊤)).isoPushout ≪≫
      (isPushout_specPullbackSections (A := A) f).isoPushout.symm).hom) x = _
  congr 2
  simp only [Iso.trans_hom, Iso.symm_hom,
    IsPushout.inr_isoPushout_hom_assoc, IsPushout.inr_isoPushout_inv]

/-- Test the scalar map on localizations of the ground ring. The localized
linear map is the first tensor inclusion, as the two maps agree on one. -/
private theorem scalar_bijective_of_localTensor {B C : Type u} [CommRing B] [CommRing C]
    [Algebra B C] (localTest : ∀ (P : Ideal B) [P.IsMaximal],
      Function.Bijective (algebraMap (Localization.AtPrime P)
        (Localization.AtPrime P ⊗[B] C))) : Function.Bijective (algebraMap B C) := by
  apply bijective_of_isLocalized_maximal
    (fun P _ => Localization.AtPrime P)
    (fun P _ => Algebra.linearMap B (Localization.AtPrime P))
    (fun P _ => Localization.AtPrime P ⊗[B] C)
    (fun P _ => TensorProduct.mk B (Localization.AtPrime P) C 1)
    (Algebra.linearMap B C)
  intro P hP
  let L := Localization.AtPrime P
  let a := Algebra.linearMap B L
  let b := TensorProduct.mk B L C 1
  have eq : IsLocalizedModule.map P.primeCompl a b (Algebra.linearMap B C) =
      (TensorProduct.mk B L C).flip 1 := by
    apply IsLocalizedModule.linearMap_ext P.primeCompl a b
    rw [IsLocalizedModule.map_comp]
    apply LinearMap.ext_ring
    change (1 : L) ⊗ₜ[B] algebraMap B C 1 = algebraMap B L 1 ⊗ₜ[B] (1 : C)
    rw [map_one, map_one]
  rw [eq]
  exact localTest P

/-- Scalar global sections can be checked over the maximal ideals of an affine base. -/
theorem bijective_appTop_of_forall_isMaximal
    {X : Scheme.{u}} {R : CommRingCat.{u}} (q : X ⟶ Spec R) [CompactSpace X] [QuasiSeparatedSpace X]
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      Function.Bijective (pullback.snd q (Spec.map (CommRingCat.ofHom (algebraMap R
        (Localization.AtPrime P))))).appTop) :
    Function.Bijective q.appTop := by
  have : QuasiCompact q := quasiCompact_of_compactSpace q
  have : QuasiSeparated q := (quasiSeparated_iff_quasiSeparatedSpace q).mpr inferInstance
  let : Algebra R Γ(X, ⊤) := ((Scheme.ΓSpecIso R).inv ≫ q.appTop).hom.toAlgebra
  apply (ConcreteCategory.isIso_iff_bijective _).mp
  apply (isIso_comp_left_iff (Scheme.ΓSpecIso R).inv _).mp
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (algebraMap R Γ(X, ⊤))
  apply scalar_bijective_of_localTensor
  intro P hP
  let L := Localization.AtPrime P
  let i := Spec.map (CommRingCat.ofHom (algebraMap R L))
  let : Algebra L Γ(pullback q i, ⊤) :=
    ((Scheme.ΓSpecIso (.of L)).inv ≫ (pullback.snd q i).appTop).hom.toAlgebra
  let e := specPullbackSectionsTensorEquiv (R := R) (A := L) q
  apply (e.bijective.of_comp_iff' _).mp
  have eq : (⇑e ∘ algebraMap L (L ⊗[R] Γ(X, ⊤))) = algebraMap L Γ(pullback q i, ⊤) :=
    funext e.commutes
  rw [eq]
  have : IsIso (pullback.snd q i).appTop := (ConcreteCategory.isIso_iff_bijective _).mpr (h P)
  exact ConcreteCategory.bijective_of_isIso
    ((Scheme.ΓSpecIso (.of L)).inv ≫ (pullback.snd q i).appTop)

end AlgebraicGeometry
