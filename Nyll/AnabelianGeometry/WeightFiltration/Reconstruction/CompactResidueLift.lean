/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkImageCover
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PointedLiftAt

/-! # Removing the auxiliary section from the residue lifting theorem -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- Every isomorphism on the given fibre lifts to the two compact models
with its actual action on that fibre. There is no marking condition. -/
@[expose] def CompactResidueLift {S B C D : Scheme} (s : S ⟶ B) (c : C ⟶ B) (d : D ⟶ B) : Prop :=
  ∀ W : pullback s c ≅ pullback s d, W.hom ≫ pullback.fst s d = pullback.fst s c →
    ∃ F : C ≅ D, F.hom ≫ d = c ∧ W.hom ≫ pullback.snd s d = pullback.snd s c ≫ F.hom

/-- Once every possible image of a given section lies on one of the
designated sections, the corresponding collection of pointed lifts
supplies a lift of every unpointed fibre isomorphism. -/
theorem compactResidueLift_of_imageCover
    {S B C D : Scheme} {I : Type} (s : S ⟶ B) (c : C ⟶ B) (d : D ⟶ B)
    (m : B ⟶ C) (n : I → (B ⟶ D)) (hm : m ≫ c = 𝟙 _) (hn : ∀ i, n i ≫ d = 𝟙 _)
    (hcover : MarkImageCover c d m n s)
    (hlift : ∀ i, OnePointResidueIsomorphismsLift s c d m (n i) hm (hn i)) :
    CompactResidueLift s c d := by
  intro W hW
  let t := chosenPlaceResidueSection s c m hm
  have ht := chosenPlaceResidueSection_projections s c m hm
  let y := t ≫ W.hom ≫ pullback.snd s d
  have hy : y ≫ d = s := by
    unfold y
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc W.hom,
      hW, ← Category.assoc, show t ≫ pullback.fst s c = 𝟙 _ from ht.1, Category.id_comp]
  have h : IsPullback (pullback.fst s c) (W.hom ≫ pullback.snd s d) s d := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ W hW rfl
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hW]
  have hmark : MarkedIsomorphismAt c d s (s ≫ m) y :=
    ⟨_, _, _, _, t, IsPullback.of_hasPullback s c, h, ht.1, ht.2.1, rfl⟩
  obtain ⟨i, hi⟩ := hcover y hy hmark
  have hi' := chosenPlaceResidueSection_projections s d (n i) (hn i)
  have hpoint : t ≫ W.hom = chosenPlaceResidueSection s d (n i) (hn i) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hW, hi'.1]
      exact ht.1
    · rw [Category.assoc, hi'.2.1]
      exact hi
  obtain ⟨F, hF, _, he⟩ := hlift i W hW hpoint
  exact ⟨F, hF, he⟩

/-- Assemble pointed lifts on a common coefficient extension. The image
cover is only needed before pulling the models to the valuation ring. -/
theorem compactResidueLift_of_pointedLiftAt
    {S A B C D : Scheme} {I : Type} (s : S ⟶ A) (r : A ⟶ B) (c : C ⟶ B) (d : D ⟶ B)
    (m : B ⟶ C) (n : I → (B ⟶ D)) (hm : m ≫ c = 𝟙 _) (hn : ∀ i, n i ≫ d = 𝟙 _)
    (hcover : MarkImageCover c d m n (s ≫ r))
    (hlift : ∀ i, PointedLiftAt s r c d m (n i) hm (hn i)) :
    CompactResidueLift s (pullback.snd c r) (pullback.snd d r) := by
  refine compactResidueLift_of_imageCover s _ _
    (baseChangeBoundarySection c r m hm) (fun i => baseChangeBoundarySection d r (n i) (hn i))
    (baseChangeBoundarySection_snd c r m hm)
    (fun i => baseChangeBoundarySection_snd d r (n i) (hn i)) ?_ hlift
  refine markImageCover_of_cartesian (n := fun i => r ≫ n i) s
    (IsPullback.of_hasPullback c r) (IsPullback.of_hasPullback d r)
    (baseChangeBoundarySection_snd c r m hm)
    (fun i => baseChangeBoundarySection_snd d r (n i) (hn i))
    (baseChangeBoundarySection_fst c r m hm)
    (fun i => baseChangeBoundarySection_fst d r (n i) (hn i)) ?_
  intro y hy h
  rw [hy] at h
  obtain ⟨i, hi⟩ := hcover y hy h
  exact ⟨i, hi.trans (Category.assoc _ _ _)⟩

end AnabelianGeometry.WeightFiltration
