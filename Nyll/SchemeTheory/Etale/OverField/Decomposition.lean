/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Geometry
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite

/-!
# Étale schemes over a field

This file proves the geometric decomposition used in the first half of
Stacks Project, Tag `02GL`: a scheme étale over a field is a coproduct of
spectra of finite separable field extensions.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory MorphismProperty Limits

namespace AlgebraicGeometry.Scheme.Etale

/-- A scheme étale over a field is a coproduct of spectra of finite separable
field extensions, indexed canonically by its points. -/
@[stacks 02GL "An étale scheme over a field is a disjoint union of spectra of finite separable \
field extensions."]
theorem exists_iso_sigmaSpec_with_point_labels (K : Type u) [Field K]
    (X : (Spec (.of K)).Etale) :
    ∃ (L : X.left → CommRingCat.{u})
      (a : ∀ x, CommRingCat.of K ⟶ L x)
      (e : (∐ fun x ↦ Spec (L x)) ≅ X.left),
      (∀ x, IsField (L x)) ∧
        (∀ x, letI := (a x).hom.toAlgebra
          Module.Finite K (L x) ∧ Algebra.IsSeparable K (L x)) ∧
        e.hom ≫ X.hom = Sigma.desc (fun x ↦ Spec.map (a x)) ∧
        (∀ x, ∃ z : Spec (L x),
          e.hom (Sigma.ι (fun x ↦ Spec (L x)) x z) = x) := by
  let structureMap : X.left ⟶ Spec (.of K) := X.hom
  let : DiscreteTopology X.left := by
    have : LocallyQuasiFinite structureMap :=
      (AlgebraicGeometry.locallyQuasiFinite_of_etale structureMap).2
    let s : Spec (.of K) := IsLocalRing.closedPoint K
    have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    have hs : structureMap ⁻¹' {s} = (Set.univ : Set X.left) := by
      ext x
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      exact iff_of_true (Subsingleton.elim (structureMap x) s) (Set.mem_univ x)
    have h := structureMap.isDiscrete_preimage_singleton s
    rw [hs] at h
    exact isDiscrete_univ_iff.mp h
  let U (x : X.left) : X.left.Opens := ⟨{x}, isOpen_discrete _⟩
  have hU (x : X.left) : IsAffineOpen (U x) :=
    IsAffineOpen.of_subsingleton Set.subsingleton_singleton
  let Y (x : X.left) : Scheme.{u} := (U x).toScheme
  let (x : X.left) : IsAffine (Y x) := hU x
  let g (x : X.left) : Y x ⟶ Spec (.of K) := (U x).ι ≫ structureMap
  let L (x : X.left) : CommRingCat.{u} := Γ(Y x, ⊤)
  let a (x : X.left) : CommRingCat.of K ⟶ L x :=
    (Scheme.ΓSpecIso (.of K)).inv ≫ (g x).appTop
  have hRingEtale (x : X.left) : (a x).hom.Etale := by
    let : Algebra K (L x) := (a x).hom.toAlgebra
    change (algebraMap K (L x)).Etale
    exact RingHom.etale_algebraMap.mpr (AlgebraicGeometry.algebra_etale_globalSections K (g x))
  have hField (x : X.left) : IsField (L x) := by
    let : Algebra K (L x) := (a x).hom.toAlgebra
    let : Algebra.Etale K (L x) := (hRingEtale x).toAlgebra
    let : _root_.IsReduced (L x) :=
      Algebra.FormallyUnramified.isReduced_of_field K (L x)
    let : Subsingleton (Y x) := by
      change Subsingleton (U x)
      exact ⟨fun p q ↦ Subtype.ext (Set.subsingleton_singleton p.property q.property)⟩
    let y : Y x := ⟨x, by simp only [TopologicalSpace.Opens.mem_mk, Set.mem_singleton_iff, U]⟩
    let : Nontrivial (L x) :=
      PrimeSpectrum.nontrivial ((Y x).isoSpec.hom y)
    rw [← PrimeSpectrum.subsingleton_iff_isField_of_isReduced]
    constructor
    intro p q
    apply (Y x).isoSpec.hom.homeomorph.symm.injective
    exact Subsingleton.elim _ _
  have hFiniteSep (x : X.left) :
      letI := (a x).hom.toAlgebra
      Module.Finite K (L x) ∧ Algebra.IsSeparable K (L x) := by
    let : Algebra K (L x) := (a x).hom.toAlgebra
    let : Algebra.Etale K (L x) := (hRingEtale x).toAlgebra
    let : Field (L x) := (hField x).toField
    let : Module.Free K (L x) := Module.Free.of_divisionRing K (L x)
    exact ⟨Algebra.FormallyUnramified.finite_of_free (R := K) (S := L x),
      Algebra.FormallyUnramified.isSeparable K (L x)⟩
  let d : (∐ fun x ↦ Y x) ⟶ X.left := Sigma.desc fun x ↦ (U x).ι
  let : IsIso d := by
    apply (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc
      (Cofan.mk X.left fun x ↦ (U x).ι)).mp
    refine nonempty_isColimit_cofanMk_of (fun x ↦ (U x).ι) ?_ ?_
    · simp only [Scheme.Opens.opensRange_ι]
      apply top_unique
      intro x _
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, Set.mem_singleton x⟩
    · intro x y hxy
      change Disjoint (U x).ι.opensRange (U y).ι.opensRange
      simp only [Scheme.Opens.opensRange_ι]
      rw [← TopologicalSpace.Opens.coe_disjoint]
      exact Set.disjoint_singleton.mpr hxy
  let e : (∐ fun x ↦ Spec (L x)) ≅ X.left :=
    (Sigma.mapIso (fun x ↦ (Y x).isoSpec)).symm ≪≫ asIso d
  have he : e.hom ≫ X.hom = Sigma.desc (fun x ↦ Spec.map (a x)) := by
    change e.hom ≫ structureMap = Sigma.desc (fun x ↦ Spec.map (a x))
    apply Sigma.hom_ext
    intro x
    calc
      (Sigma.ι (fun x ↦ Spec (L x)) x ≫ e.hom) ≫ structureMap =
          (Y x).isoSpec.inv ≫ (U x).ι ≫ structureMap := by
        simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
          Sigma.ι_mapIso_inv_assoc, asIso_hom, d, Sigma.ι_comp_desc_assoc]
      _ = Spec.map (a x) := by
        simpa only [g, a, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] using
          (Scheme.isoSpec_inv_naturality (g x)).symm
      _ = Sigma.ι (fun x ↦ Spec (L x)) x ≫
          Sigma.desc (fun x ↦ Spec.map (a x)) :=
        (Sigma.ι_comp_desc (fun x ↦ Spec.map (a x)) x).symm
  have hePoint (x : X.left) :
      ∃ z : Spec (L x), e.hom (Sigma.ι (fun x ↦ Spec (L x)) x z) = x := by
    let p : Y x := ⟨x, by
      change x ∈ ({x} : Set X.left)
      exact Set.mem_singleton x⟩
    refine ⟨(Y x).isoSpec.hom p, ?_⟩
    have hcomponent : Sigma.ι (fun x ↦ Spec (L x)) x ≫ e.hom =
        (Y x).isoSpec.inv ≫ (U x).ι := by
      simp only [e, Iso.trans_hom, Iso.symm_hom,
        Sigma.ι_mapIso_inv_assoc, asIso_hom, d]
      rw [Sigma.ι_comp_desc]
    change (Sigma.ι (fun x ↦ Spec (L x)) x ≫ e.hom)
      ((Y x).isoSpec.hom p) = x
    rw [hcomponent]
    exact congrArg (fun y : Y x ↦ (U x).ι y) (Scheme.hom_inv_apply (Y x).isoSpec p)
  exact ⟨L, a, e, hField, hFiniteSep, he, hePoint⟩

/-- A scheme étale over a field is a coproduct of spectra of finite separable
field extensions, indexed by its points. -/
@[stacks 02GL "An étale scheme over a field is a disjoint union of spectra of finite separable \
field extensions."]
theorem exists_iso_sigmaSpec (K : Type u) [Field K]
    (X : (Spec (.of K)).Etale) :
    ∃ (L : X.left → CommRingCat.{u})
      (a : ∀ x, CommRingCat.of K ⟶ L x)
      (e : (∐ fun x ↦ Spec (L x)) ≅ X.left),
      (∀ x, IsField (L x)) ∧
        (∀ x, letI := (a x).hom.toAlgebra
          Module.Finite K (L x) ∧ Algebra.IsSeparable K (L x)) ∧
        e.hom ≫ X.hom = Sigma.desc (fun x ↦ Spec.map (a x)) := by
  obtain ⟨L, a, e, hField, hFiniteSep, he, _⟩ :=
    exists_iso_sigmaSpec_with_point_labels K X
  exact ⟨L, a, e, hField, hFiniteSep, he⟩

end AlgebraicGeometry.Scheme.Etale
