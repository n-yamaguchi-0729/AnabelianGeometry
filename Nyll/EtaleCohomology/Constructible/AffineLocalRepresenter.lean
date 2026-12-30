/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Constructible.FiniteEtaleSheaf
public import Nyll.EtaleCohomology.Constructible.FiniteLocallyConstantSet
public import Nyll.EtaleCohomology.Constructible.LocalRepresenters
public import Nyll.EtaleCohomology.Constructible.SigmaRepresenter
public import Nyll.EtaleCohomology.Sites.EtaleRestriction
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# A single affine cover with a finite étale representer

A finite locally constant set sheaf on a quasi-compact scheme becomes represented
by a finite étale scheme after ordinary restriction to one affine surjective
étale cover. We combine a finite affine family of local representers by its
disjoint union. The construction does not assume a ground field,
noetherianity, or quasi-separatedness.
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace EtaleCohomology

variable {X : Scheme.{u}} {G : Sheaf X.smallEtaleTopology (Type u)}

/-- On a quasi-compact base, a finite locally constant set sheaf has a finite
étale representer after restriction to one affine surjective étale cover. -/
theorem IsEtaleFiniteLocallyConstantSet.exists_affine_localRepresenter
    [CompactSpace X] (hG : IsEtaleFiniteLocallyConstantSet G) :
    ∃ (V : Scheme.{u}) (f : V ⟶ X) (hf : Etale f),
      IsAffine V ∧ Surjective f ∧ ∃ W : FiniteEtale V,
        Nonempty (((smallEtaleCompose (hj := hf) f).op ⋙ G.obj).RepresentableBy
          ((finiteEtaleInclusion V).obj W)) := by
  obtain ⟨𝒱, hfinite, hRep⟩ := hG.exists_finite_affine_localRepresenters
  have : Finite 𝒱.I₀ := hfinite
  let U : 𝒱.I₀ → X.Etale := fun b =>
    MorphismProperty.Over.mk ⊤ (𝒱.cover.f b) (𝒱.map_prop b)
  let W : ∀ b : 𝒱.I₀, FiniteEtale (U b).left := fun b => Classical.choose (hRep b)
  have hW (b : 𝒱.I₀) :
      ((smallEtaleCompose (U b).hom).op ⋙ G.obj).RepresentableBy
        ((finiteEtaleInclusion (U b).left).obj (W b)) :=
    Classical.choice (Classical.choose_spec (hRep b))
  let T : FiniteEtale (∐ fun b : 𝒱.I₀ => (U b).left) :=
    MorphismProperty.Over.mk ⊤ (Limits.Sigma.map (fun b => (W b).hom))
      (IsFiniteEtale.sigmaMap (fun b => (W b).hom))
  refine ⟨(etaleSigma U).left, (etaleSigma U).hom, (etaleSigma U).prop, ?_, ?_,
    T, ⟨etaleSigmaRestrictionRepresentableBy U G
      (fun b => (finiteEtaleInclusion (U b).left).obj (W b)) hW⟩⟩
  · change IsAffine (∐ fun b : 𝒱.I₀ => Spec (𝒱.X b))
    infer_instance
  · constructor
    intro x
    obtain ⟨y, hy⟩ := 𝒱.covers x
    refine ⟨Sigma.ι (fun b : 𝒱.I₀ => Spec (𝒱.X b)) (𝒱.idx x) y, ?_⟩
    change (Sigma.desc 𝒱.f) (Sigma.ι (fun b : 𝒱.I₀ => Spec (𝒱.X b)) (𝒱.idx x) y) = x
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
    exact hy

end EtaleCohomology
