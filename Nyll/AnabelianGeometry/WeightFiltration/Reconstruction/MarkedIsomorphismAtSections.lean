/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ChosenPlaceMarkedResidueSections
public import Nyll.SchemeTheory.Morphisms.MarkedIsomorphismAt

/-! # Marked isomorphisms at the specializations of actual sections -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- At the points obtained from two sections, the Cartesian formulation is
equivalent to an isomorphism carrying the literal residue sections. -/
theorem markedIsomorphismAt_sections_iff
    {B C D S : Scheme} (c : C ⟶ B) (d : D ⟶ B)
    (m : B ⟶ C) (n : B ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _) (s : S ⟶ B) :
    MarkedIsomorphismAt c d s (s ≫ m) (s ≫ n) ↔
      ∃ W : pullback s c ≅ pullback s d, W.hom ≫ pullback.fst s d = pullback.fst s c ∧
        chosenPlaceResidueSection s c m hm ≫ W.hom = chosenPlaceResidueSection s d n hn := by
  have h₁ := chosenPlaceResidueSection_projections s c m hm
  have h₂ := chosenPlaceResidueSection_projections s d n hn
  constructor
  · intro h
    obtain ⟨F, hF, hmark⟩ := h.exists_iso _ h₁.1 h₁.2.1
    refine ⟨F, hF, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, hF, h₁.1, h₂.1]
    · rw [Category.assoc, hmark, h₂.2.1]
  · rintro ⟨F, hF, hmark⟩
    have h : IsPullback (pullback.fst s c) (F.hom ≫ pullback.snd s d) s d := by
      refine IsPullback.of_iso_pullback ⟨?_⟩ F hF rfl
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, hF]
    refine ⟨_, _, _, _, chosenPlaceResidueSection s c m hm, IsPullback.of_hasPullback s c,
      h, h₁.1, h₁.2.1, ?_⟩
    rw [← Category.assoc, hmark, h₂.2.1]

/-- Passing to the literal coefficient extension keeps the same predicate
on marked points over the new base. -/
theorem markedIsomorphismAt_baseChange_iff
    {B C D S R : Scheme} (c : C ⟶ B) (d : D ⟶ B)
    (m : B ⟶ C) (n : B ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (r : R ⟶ B) (s : S ⟶ R) :
    MarkedIsomorphismAt (pullback.snd c r) (pullback.snd d r) s
        (s ≫ baseChangeBoundarySection c r m hm) (s ≫ baseChangeBoundarySection d r n hn) ↔
      MarkedIsomorphismAt c d (s ≫ r) ((s ≫ r) ≫ m) ((s ≫ r) ≫ n) := by
  have h₁ : (s ≫ baseChangeBoundarySection c r m hm) ≫ pullback.snd c r = s := by
    rw [Category.assoc, baseChangeBoundarySection_snd, Category.comp_id]
  have h₂ : (s ≫ baseChangeBoundarySection d r n hn) ≫ pullback.snd d r = s := by
    rw [Category.assoc, baseChangeBoundarySection_snd, Category.comp_id]
  rw [MarkedIsomorphismAt.baseChange_iff (IsPullback.of_hasPullback c r).flip
    (IsPullback.of_hasPullback d r).flip h₁ h₂]
  simp only [Category.assoc, baseChangeBoundarySection_fst]

end AnabelianGeometry.WeightFiltration
