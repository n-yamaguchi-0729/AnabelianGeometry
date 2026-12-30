/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.Morphisms.UnramifiedHomExt
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.EpiMono
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProper

/-!
# Faithful finite étale pullback to a proper closed fibre

Over any local ring, finite étale morphisms on a proper scheme are determined
by their restriction to the closed fibre by the Stacks specialization criterion.
The separate equalizer argument treats relative maps with a separated unramified
target. Both statements apply to arbitrary local rings.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

/-- A finite étale morphism over a proper scheme over a local ring is an
isomorphism if it is an isomorphism over the closed fibre. -/
theorem isIso_of_isIso_pullback_closedFibre_of_isFinite_of_etale_of_isProper
    {R : Type u} [CommRing R] [IsLocalRing R]
    {X U : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (π : U ⟶ X) [IsFinite π] [Etale π]
    (hk : IsIso (pullback.snd π
      (pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))))) :
    IsIso π := by
  let i := pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  let : IsIso (pullback.snd π i) := hk
  rw [Scheme.Hom.isIso_iff_finrank_eq]
  funext x
  obtain ⟨y, ⟨z, rfl⟩, hxy⟩ :=
    exists_specializes_mem_range_pullback_fst_of_isProper R (I := IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R)) f x
  have hconst := Scheme.Hom.isLocallyConstant_finrank π
  have hxyRank : Scheme.Hom.finrank π (i z) = Scheme.Hom.finrank π x :=
    hxy.mem_closed (hconst.isClopen_fiber (Scheme.Hom.finrank π x)).isClosed rfl
  have hiRank : Scheme.Hom.finrank π (i z) = 1 :=
    (Scheme.Hom.finrank_pullback_snd π i z).symm.trans
      (congrFun (Scheme.Hom.finrank_eq_one_of_isIso (pullback.snd π i)) z)
  exact hxyRank.symm.trans hiRank


/-- Relative maps into a separated unramified scheme are determined by the
closed fibre when their source is proper over a local ring. -/
theorem Over.hom_ext_of_closedFiber_of_isProper
    {R : Type u} [CommRing R] [IsLocalRing R]
    {S : Scheme.{u}} {U V : Over S}
    (f : U.left ⟶ AlgebraicGeometry.Spec (CommRingCat.of R)) [IsProper f]
    [FormallyUnramified V.hom] [LocallyOfFiniteType V.hom] [IsSeparated V.hom]
    (a b : U ⟶ V)
    (h : pullback.fst f
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) ≫ a.left =
      pullback.fst f
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) ≫ b.left) :
    a = b := by
  let j := pullback.fst f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  let T : Over S := Over.mk (j ≫ U.hom)
  let i : T ⟶ U := Over.homMk j rfl
  have hi : i ≫ a = i ≫ b := CategoryTheory.Over.OverMorphism.ext h
  let l : T ⟶ equalizer a b := equalizer.lift i hi
  let e : (equalizer a b).left ⟶ U.left := (equalizer.ι a b).left
  have hl : l.left ≫ e = j :=
    congrArg (fun q : T ⟶ U ↦ q.left) (equalizer.lift_ι i hi)
  have heFinite : IsFinite e := by
    dsimp only [e]
    infer_instance
  have heEtale : Etale e := by
    dsimp only [e]
    infer_instance
  have heMono : Mono e := by
    dsimp only [e]
    infer_instance
  have hcond : l.left ≫ e = 𝟙 T.left ≫ j := by
    rw [Category.id_comp]
    exact hl
  have hs : IsSplitEpi (pullback.snd e j) :=
    IsSplitEpi.mk' ⟨pullback.lift l.left (𝟙 T.left) hcond,
      pullback.lift_snd l.left (𝟙 T.left) hcond⟩
  have hk : IsIso (pullback.snd e j) := isIso_of_mono_of_isSplitEpi _
  have he : IsIso e :=
    isIso_of_isIso_pullback_closedFibre_of_isFinite_of_etale_of_isProper f e hk
  apply CategoryTheory.Over.OverMorphism.ext
  apply (cancel_epi e).mp
  exact congrArg (fun q : equalizer a b ⟶ V ↦ q.left) (equalizer.condition a b)

namespace FiniteEtale

/-- Pullback to the closed fibre of a proper scheme over any local ring is
faithful on finite étale schemes. No henselian or Noetherian hypothesis is needed. -/
theorem pullback_faithful_closedFiber_of_isProper
    {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] :
    (FiniteEtale.pullback
      (pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))).Faithful where
  map_injective {A B} a b hab := by
    let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let i := pullback.fst f r
    let F := (equivStacks X).functor
    let G := (equivStacks (Limits.pullback f r)).functor
    let : (finiteEtaleBaseChange i).Faithful :=
      faithful_finiteEtaleBaseChange_of_forall_exists_specializes i
        (exists_specializes_mem_range_pullback_fst_of_isProper R
          (IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R)) f)
    apply F.map_injective
    apply (finiteEtaleBaseChange i).map_injective
    exact congrArg (fun g : (FiniteEtale.pullback i).obj A ⟶
      (FiniteEtale.pullback i).obj B => G.map g) hab

end FiniteEtale
end AlgebraicGeometry
