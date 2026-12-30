/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueSectionDVRLift

/-! # Isomorphism invariance of lifting at a fixed pair of sections -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

private theorem exists_marked_residue_iso
    {A S C C' : Scheme} (s : S ⟶ A) (c : C ⟶ A) (c' : C' ⟶ A)
    (m : A ⟶ C) (m' : A ⟶ C') (hm : m ≫ c = 𝟙 _) (hm' : m' ≫ c' = 𝟙 _)
    (I : C' ≅ C) (hI : I.hom ≫ c = c') (hi : m' ≫ I.hom = m) :
    ∃ u : pullback s c' ≅ pullback s c,
      u.hom ≫ pullback.fst s c = pullback.fst s c' ∧
      u.hom ≫ pullback.snd s c = pullback.snd s c' ≫ I.hom ∧
      chosenPlaceResidueSection s c' m' hm' ≫ u.hom = chosenPlaceResidueSection s c m hm := by
  have h : IsPullback c' I.hom (𝟙 A) c :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id c').trans hI.symm⟩
  have h' : IsPullback (pullback.fst s c') (pullback.snd s c' ≫ I.hom) s c := by
    have ht := (IsPullback.of_hasPullback s c').paste_vert h
    rwa [Category.comp_id] at ht
  have h₁ := chosenPlaceResidueSection_projections s c' m' hm'
  have h₂ := chosenPlaceResidueSection_projections s c m hm
  refine ⟨h'.isoPullback, h'.isoPullback_hom_fst, h'.isoPullback_hom_snd,
    pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, h'.isoPullback_hom_fst, h₁.1, h₂.1]
  · rw [Category.assoc, h'.isoPullback_hom_snd, ← Category.assoc, h₁.2.1,
      Category.assoc, hi, h₂.2.1]

/-- A lift of the actual residue isomorphism transports along isomorphisms
of the two pointed models. The residue map retains both projections. -/
theorem OnePointResidueIsomorphismsLift.of_iso
    {A S C D C' D' : Scheme} {s : S ⟶ A}
    {c : C ⟶ A} {d : D ⟶ A} {c' : C' ⟶ A} {d' : D' ⟶ A}
    {m : A ⟶ C} {n : A ⟶ D} {m' : A ⟶ C'} {n' : A ⟶ D'}
    {hm : m ≫ c = 𝟙 _} {hn : n ≫ d = 𝟙 _} {hm' : m' ≫ c' = 𝟙 _} {hn' : n' ≫ d' = 𝟙 _}
    (h : OnePointResidueIsomorphismsLift s c' d' m' n' hm' hn')
    (I : C' ≅ C) (J : D' ≅ D) (hI : I.hom ≫ c = c') (hJ : J.hom ≫ d = d')
    (hi : m' ≫ I.hom = m) (hj : n' ≫ J.hom = n) :
    OnePointResidueIsomorphismsLift s c d m n hm hn := by
  obtain ⟨u, hu, hu', hum⟩ := exists_marked_residue_iso s c c' m m' hm hm' I hI hi
  obtain ⟨v, hv, hv', hvn⟩ := exists_marked_residue_iso s d d' n n' hn hn' J hJ hj
  intro W hW hw
  let W' := u ≪≫ W ≪≫ v.symm
  have hV : v.inv ≫ pullback.fst s d' = pullback.fst s d := (Iso.inv_comp_eq v).mpr hv.symm
  have hW' : W'.hom ≫ pullback.fst s d' = pullback.fst s c' := by
    change (u.hom ≫ W.hom ≫ v.inv) ≫ _ = _
    rw [Category.assoc, Category.assoc, hV, hW, hu]
  have hw' : chosenPlaceResidueSection s c' m' hm' ≫ W'.hom =
      chosenPlaceResidueSection s d' n' hn' := by
    change _ ≫ u.hom ≫ W.hom ≫ v.inv = _
    rw [← Category.assoc, hum, ← Category.assoc, hw]
    exact (Iso.comp_inv_eq v).mpr hvn.symm
  obtain ⟨F, hF, hmark, hres⟩ := h W' hW' hw'
  refine ⟨I.symm ≪≫ F ≪≫ J, ?_, ?_, ?_⟩
  · change (I.inv ≫ F.hom ≫ J.hom) ≫ d = c
    rw [Category.assoc, Category.assoc, hJ, hF]
    exact (Iso.inv_comp_eq I).mpr hI.symm
  · change m ≫ I.inv ≫ F.hom ≫ J.hom = n
    rw [← hi, Category.assoc, I.hom_inv_id_assoc, ← Category.assoc, hmark, hj]
  · change W.hom ≫ pullback.snd s d = pullback.snd s c ≫ I.inv ≫ F.hom ≫ J.hom
    apply (Iso.cancel_iso_hom_left u _ _).mp
    rw [← Category.assoc u.hom (pullback.snd s c), hu', Category.assoc,
      I.hom_inv_id_assoc, ← Category.assoc (pullback.snd s c') F.hom, ← hres]
    change _ = ((u.hom ≫ W.hom ≫ v.inv) ≫ pullback.snd s d') ≫ J.hom
    rw [Category.assoc, Category.assoc, Category.assoc, ← hv', v.inv_hom_id_assoc]

end AnabelianGeometry.WeightFiltration
