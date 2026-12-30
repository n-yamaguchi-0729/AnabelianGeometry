/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Cover.Open
public import StacksFrontier.AlgebraicGeometry.FiniteEtaleColimits.SplitLocal

/-!
# Étale local splitting of finite étale morphisms

Every finite étale morphism becomes a finite disjoint union of copies of the
base on an étale cover. An affine refinement of the Stacks étale neighbourhood gives the splitting
  cover.
The trivializing isomorphisms commute with the projections to the cover.

The rank may vary between members of the cover. No connectedness or
noetherian hypothesis, and no choice of a ground field, is imposed.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- At every point of the base, a finite étale morphism splits on an affine
étale neighbourhood as a finite disjoint union of copies of that neighbourhood. -/
theorem IsFiniteEtale.exists_etale_splitting {Y X : Scheme.{u}}
    (f : Y ⟶ X) [IsFiniteEtale f] (x : X) :
    ∃ (U : Scheme.{u}) (g : U ⟶ X), IsAffine U ∧ Etale g ∧ x ∈ Set.range g ∧
      ∃ (n : ℕ) (E : (∐ fun _ : ULift.{u} (Fin n) => U) ≅ pullback f g),
        E.hom ≫ pullback.snd f g = Sigma.desc (fun _ : ULift.{u} (Fin n) => 𝟙 U) := by
  classical
  obtain ⟨U, g, hg, u, hu, ι, hι, E, hE⟩ := Stacks.Etale.exists_etale_pullback_iso_sigma f x
  let : Etale g := hg
  let i := U.affineCover.idx u
  let V := U.affineCover.X i
  let a : V ⟶ U := U.affineCover.f i
  obtain ⟨v, hv⟩ := U.affineCover.covers u
  have hsplit : Stacks.Etale.IsSplitCover (pullback.snd f g) := ⟨ι, hι, E, hE⟩
  obtain ⟨κ, hκ, e, he⟩ := (Stacks.Etale.isSplitCover_pullback_snd_comp f g a).mp
    (Stacks.Etale.isSplitCover_pullback_snd hsplit a)
  let : Finite κ := hκ
  let : Fintype κ := Fintype.ofFinite κ
  let n := Fintype.card κ
  let j : ULift.{u} (Fin n) ≃ κ := Equiv.ulift.trans (Fintype.equivFin κ).symm
  let reindex : (∐ fun _ : ULift.{u} (Fin n) => V) ≅ ∐ fun _ : κ => V :=
    { hom := Sigma.desc fun k => Sigma.ι (fun _ : κ => V) (j k)
      inv := Sigma.desc fun k => Sigma.ι (fun _ : ULift.{u} (Fin n) => V) (j.symm k)
      hom_inv_id := by
        apply Sigma.hom_ext
        intro k
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, j.symm_apply_apply, Category.comp_id]
      inv_hom_id := by
        apply Sigma.hom_ext
        intro k
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, j.apply_symm_apply, Category.comp_id] }
  refine ⟨V, a ≫ g, inferInstance, inferInstance, ⟨v, ?_⟩, n, reindex ≪≫ e.symm, ?_⟩
  · rw [Scheme.Hom.comp_apply]
    exact (congrArg g hv).trans hu
  · have hinv : e.inv ≫ pullback.snd f (a ≫ g) = Sigma.desc (fun _ : κ => 𝟙 V) := by
      rw [← he, Iso.inv_hom_id_assoc]
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hinv]
    apply Sigma.hom_ext
    intro k
    dsimp only [reindex]
    simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]

/-- A finite étale morphism has an étale cover by affine schemes on which it
is a finite disjoint union of copies of the base. The finite rank can depend
on the member of the cover. -/
theorem IsFiniteEtale.exists_etale_splitting_cover {Y X : Scheme.{u}}
    (f : Y ⟶ X) [IsFiniteEtale f] :
    ∃ 𝒰 : X.Cover.{u} (Scheme.precoverage (show MorphismProperty Scheme.{u} from @Etale)),
      (∀ i : 𝒰.I₀, IsAffine (𝒰.X i)) ∧
      ∀ i : 𝒰.I₀, ∃ (n : ℕ)
        (E : (∐ fun _ : ULift.{u} (Fin n) => 𝒰.X i) ≅ pullback f (𝒰.f i)),
        E.hom ≫ pullback.snd f (𝒰.f i) =
          Sigma.desc (fun _ : ULift.{u} (Fin n) => 𝟙 (𝒰.X i)) := by
  classical
  choose U g hU hg hp n E hE using fun x : X => IsFiniteEtale.exists_etale_splitting f x
  let 𝒰 : X.Cover.{u} (Scheme.precoverage (show MorphismProperty Scheme.{u} from @Etale)) :=
    Scheme.Cover.mkOfCovers X U g (fun x => ⟨x, hp x⟩) hg
  exact ⟨𝒰, hU, fun i => ⟨n i, E i, hE i⟩⟩

end AlgebraicGeometry
