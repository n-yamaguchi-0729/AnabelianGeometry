/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Constructible.AffineLocalRepresenter
public import Nyll.EtaleCohomology.Sites.EtaleRestriction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianStalkBaseChange
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

public import Nyll.EtaleCohomology.Constructible.FiniteEtaleSheaf
public import Nyll.EtaleCohomology.Constructible.FiniteLocallyConstantSet
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.AffineAnd
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Literal spectrum coordinates for a finite étale local representer

We replace an affine étale cover and its finite étale representing scheme by
the spectra of their global section rings. The fully faithful spectrum functor
supplies ring maps with these precise spectra. Restriction of the original
sheaf remains represented: the map/pullback adjunction transports the
representing equivalence, and an actual cartesian square identifies the
resulting pullback with the new spectrum.

The base ring is arbitrary; no field or noetherian hypothesis is used.
-/

@[expose] public section

open Stacks.EtaleCohomology (smallEtaleBaseChange)
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

noncomputable section

open AlgebraicGeometry.Scheme.Etale (smallEtaleComposeBaseChangeAdj)
open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace EtaleCohomology

private def restrictionRepresentableByBaseChange {X Y Z : Scheme.{u}}
    (f : Y ⟶ X) (e : Z ⟶ Y) (f' : Z ⟶ X)
    [Etale f] [Etale e] [Etale f'] (he : f' = e ≫ f)
    (G : Sheaf X.smallEtaleTopology (Type u)) (W : Y.Etale)
    (h : ((smallEtaleCompose f).op ⋙ G.obj).RepresentableBy W) :
    ((smallEtaleCompose f').op ⋙ G.obj).RepresentableBy ((smallEtaleBaseChange e).obj W) := by
  let c : smallEtaleCompose f' ≅ smallEtaleCompose e ⋙ smallEtaleCompose f :=
    MorphismProperty.Over.mapComp (P := show MorphismProperty Scheme.{u} from @Etale) ⊤
      (show Etale e from inferInstance) (show Etale f from inferInstance) f' he
  let r := ((smallEtaleComposeBaseChangeAdj e).representableBy W).ofIso
    (Functor.isoWhiskerLeft (smallEtaleCompose e).op h.toIso)
  exact r.ofIso (Functor.isoWhiskerRight (NatIso.op c) G.obj)

/-- A finite locally constant sheaf on `Spec R` is represented after restriction
along a faithfully flat étale ring map `R → B` by a literal finite étale map
`Spec C → Spec B`. Both the ring properties and the representing equivalence
are transported from the constructed affine local representer. -/
theorem IsEtaleFiniteLocallyConstantSet.exists_spec_localRepresenter_faithfullyFlat
    {R : CommRingCat.{u}} {G : Sheaf (Spec R).smallEtaleTopology (Type u)}
    (hG : IsEtaleFiniteLocallyConstantSet G) :
    ∃ (B C : CommRingCat.{u}) (f : R →+* B) (g : B →+* C)
      (hf : Etale (Spec.map (CommRingCat.ofHom f)))
      (hg : IsFiniteEtale (Spec.map (CommRingCat.ofHom g))),
      f.FaithfullyFlat ∧ f.Etale ∧ g.FiniteEtale ∧
        Nonempty (((smallEtaleCompose (hj := hf) (Spec.map (CommRingCat.ofHom f))).op ⋙
          G.obj).RepresentableBy
            (MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom g)) hg.toEtale)) := by
  obtain ⟨V, fV, hfV, hV, hsurj, W, ⟨hW⟩⟩ := hG.exists_affine_localRepresenter
  let _ : IsAffine V := hV
  let _ : Etale fV := hfV
  let _ : Surjective fV := hsurj
  have : IsAffine W.left := inferInstance
  let B : CommRingCat.{u} := Γ(V, ⊤)
  let C : CommRingCat.{u} := Γ(W.left, ⊤)
  let eV : V ≅ Spec B := V.isoSpec
  let eW : W.left ≅ Spec C := W.left.isoSpec
  let f : R ⟶ B := Spec.preimage (eV.inv ≫ fV)
  let g : B ⟶ C := Spec.preimage (eW.inv ≫ W.hom ≫ eV.hom)
  have hfEq : Spec.map f = eV.inv ≫ fV := Spec.map_preimage _
  have hgEq : Spec.map g = eW.inv ≫ W.hom ≫ eV.hom := Spec.map_preimage _
  have hf : Etale (Spec.map f) := by rw [hfEq]; infer_instance
  have hg : IsFiniteEtale (Spec.map g) := by
    rw [hgEq]
    exact ⟨⟩
  have hfSurj : Surjective (Spec.map f) := by rw [hfEq]; infer_instance
  have hfFaithful : f.hom.FaithfullyFlat :=
    (flat_and_surjective_SpecMap_iff f).mp ⟨inferInstance, hfSurj⟩
  have hfRing : f.hom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp hf
  have hgRing : g.hom.FiniteEtale :=
    (HasAffineProperty.SpecMap_iff_of_affineAnd (P := @IsFiniteEtale)
      inferInstance RingHom.FiniteEtale.respectsIso g).mp hg
  let W' : (Spec B).Etale := MorphismProperty.Over.mk ⊤ (Spec.map g) hg.toEtale
  have hpb : IsPullback eW.inv (Spec.map g) W.hom eV.inv := by
    apply IsPullback.of_horiz_isIso
    refine ⟨?_⟩
    exact (Iso.eq_comp_inv eV).mpr (by
      exact (Category.assoc eW.inv W.hom eV.hom).trans hgEq.symm)
  let wIso : W' ≅ (smallEtaleBaseChange eV.inv).obj ((finiteEtaleInclusion V).obj W) :=
    MorphismProperty.Over.isoMk hpb.isoPullback hpb.isoPullback_hom_snd
  let h' := (restrictionRepresentableByBaseChange fV eV.inv (Spec.map f) hfEq G
    ((finiteEtaleInclusion V).obj W) hW).ofIsoObj wIso
  exact ⟨B, C, f.hom, g.hom, hf, hg, hfFaithful, hfRing, hgRing, ⟨h'⟩⟩

end EtaleCohomology
