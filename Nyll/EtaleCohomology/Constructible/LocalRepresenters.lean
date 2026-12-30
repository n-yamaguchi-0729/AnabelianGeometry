/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Constructible.FiniteEtaleSheaf
public import Nyll.EtaleCohomology.Constructible.FiniteLocallyConstantSet
public import Nyll.EtaleCohomology.Sites.EtaleRestriction
public import Nyll.EtaleCohomology.Sites.SetPullbackComposition
public import Nyll.SchemeTheory.Etale.FiniteAffineCover
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Yoneda
public import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.FiniteCoproduct

/-!
# Local scheme representers of finite locally constant sheaves

An étale trivialization gives actual finite étale representers of the
restricted presheaf. Its representing equivalence is natural on the local
small site, so its universal section can be used to construct descent maps.
Global representability still requires effective descent.
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace EtaleCohomology

variable {X : Scheme.{u}} {G : Sheaf X.smallEtaleTopology (Type u)}

/-- On a quasi-compact base the ordinary local representers can be chosen on
a finite affine étale cover. No common cardinality of the models is required. -/
theorem IsEtaleFiniteLocallyConstantSet.exists_finite_affine_localRepresenters
    [CompactSpace X] (hG : IsEtaleFiniteLocallyConstantSet G) :
    ∃ 𝒱 : Scheme.AffineCover.{u} (show MorphismProperty Scheme.{u} from @Etale) X,
      Finite 𝒱.I₀ ∧ ∀ b : 𝒱.I₀, ∃ W : FiniteEtale (𝒱.cover.X b),
        Nonempty (((smallEtaleCompose (hj := 𝒱.map_prop b)
          (𝒱.cover.f b)).op ⋙ G.obj).RepresentableBy
          ((finiteEtaleInclusion (𝒱.cover.X b)).obj W)) := by
  obtain ⟨𝒰, h𝒰⟩ := hG
  obtain ⟨𝒱, e, hfinite, _, _, _, _⟩ :=
    Scheme.Cover.exists_finite_affine_etale_refinement 𝒰
  refine ⟨𝒱, hfinite, fun b => ?_⟩
  have : Etale (𝒱.cover.f b) := 𝒱.map_prop b
  obtain ⟨A, hA, ⟨eA⟩⟩ := h𝒰 (e.s₀ b)
  let ecomp : etaleSetPullback (𝒱.cover.f b) ≅
      etaleSetPullback (e.h₀ b ≫ 𝒰.f (e.s₀ b)) :=
    eqToIso (congrArg (fun k => etaleSetPullback k) (e.w₀ b).symm)
  let eModel : (etaleSetPullback (𝒱.cover.f b)).obj G ≅
      (constantSheaf (𝒱.cover.X b).smallEtaleTopology (Type u)).obj A :=
    ecomp.app G ≪≫ (etaleSetPullbackCompIso (e.h₀ b) (𝒰.f (e.s₀ b))).app G ≪≫
      (etaleSetPullback (e.h₀ b)).mapIso eA ≪≫
        (etaleSetPullbackConstantIso (e.h₀ b)).app A
  let U := etaleCopies (𝒱.cover.X b) A
  have : IsFinite U.hom := isFinite_sigmaDesc (f := fun _ : A => 𝟙 (𝒱.cover.X b))
  have : Etale U.hom := U.prop
  let W : FiniteEtale (𝒱.cover.X b) := MorphismProperty.Over.mk ⊤ U.hom ⟨⟩
  let eW : (finiteEtaleSheaf (𝒱.cover.X b)).obj W ≅
      (etaleRestriction (𝒱.cover.f b) (Type u)).obj G :=
    etaleCopiesSheafIso (𝒱.cover.X b) A ≪≫ eModel.symm ≪≫
      (etaleSetPullbackRestrictionIso (𝒱.cover.f b)).app G
  exact ⟨W, ⟨Functor.representableByEquiv.symm
    ((sheafToPresheaf (𝒱.cover.X b).smallEtaleTopology (Type u)).mapIso eW)⟩⟩

end EtaleCohomology
