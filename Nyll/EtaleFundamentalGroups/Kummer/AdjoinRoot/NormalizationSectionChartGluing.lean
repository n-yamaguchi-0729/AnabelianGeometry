/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Gluing the charts of a finite normalization with reduced boundary -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace EtaleFundamentalGroups.Kummer

universe u

private theorem of_openNeighborhoods {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] {Y B : Scheme.{u}} (f : Y ⟶ B)
    (h : ∀ y : Y, ∃ (V : Scheme.{u}) (j : V ⟶ Y),
      IsOpenImmersion j ∧ y ∈ Set.range j ∧ P (j ≫ f)) :
    P f := by
  classical
  choose V j hj hmem hP using h
  let 𝒰 : Y.OpenCover :=
    { I₀ := Y
      X := V
      f := j
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun y ↦ ⟨y, hmem y⟩, hj⟩ }
  exact IsZariskiLocalAtSource.of_openCover (P := P) 𝒰 hP

/-- For a cartesian square, a point over the range of one side lifts
to the corresponding chart on the pullback. -/
theorem mem_range_snd_of_isPullback {X Y Z P : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) {y : Y} (hy : g y ∈ Set.range f) :
    y ∈ Set.range snd := by
  have hmem : y ∈ Set.range (pullback.snd f g) := by
    rw [Scheme.Pullback.range_snd]
    exact hy
  obtain ⟨x, hx⟩ := hmem
  have hcomp : h.isoPullback.inv ≫ snd = pullback.snd f g :=
    (congrArg (fun v : P ⟶ Y ↦ h.isoPullback.inv ≫ v) h.isoPullback_hom_snd.symm).trans
      (Iso.inv_hom_id_assoc h.isoPullback _)
  exact ⟨h.isoPullback.inv x, (congrArg (fun k : pullback f g ⟶ Y ↦ k x) hcomp).trans hx⟩

private theorem isFinite_reduced_comap
    {X Y B : Scheme.{u}} (n : Y ⟶ X) [IsFinite n] (f : X ⟶ B)
    (I : X.IdealSheafData) [IsFinite (I.subschemeι ≫ f)] :
    IsFinite ((I.comap n).radical.subschemeι ≫ n ≫ f) := by
  let F := I.comap n
  let a := Scheme.IdealSheafData.inclusion F.le_radical
  have ha : a ≫ F.subschemeι = F.radical.subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι _
  let : IsClosedImmersion (a ≫ F.subschemeι) := ha ▸ inferInstanceAs
    (IsClosedImmersion F.radical.subschemeι)
  let : IsClosedImmersion a := IsClosedImmersion.of_comp_isClosedImmersion a F.subschemeι
  let c := (I.comapIso n).hom
  let b := pullback.snd n I.subschemeι
  let : IsFinite b :=
    MorphismProperty.of_isPullback (P := @IsFinite) (IsPullback.of_hasPullback n I.subschemeι)
      (inferInstanceAs (IsFinite n))
  have hc : c ≫ pullback.fst n I.subschemeι = F.subschemeι :=
    I.comapIso_hom_fst n
  change IsFinite (F.radical.subschemeι ≫ n ≫ f)
  rw [← ha, ← hc, Category.assoc, Category.assoc, ← Category.assoc (pullback.fst n I.subschemeι),
    pullback.condition, Category.assoc]
  change IsFinite (a ≫ c ≫ b ≫ I.subschemeι ≫ f)
  infer_instance

/-- A finite normalization with a smooth complement and the indicated
section charts is smooth and proper. Its actual reduced inverse image of
the original boundary is finite étale over the base. -/
theorem smooth_proper_and_finiteEtale_of_normalization_charts
    {X Y B : Scheme.{u}} (n : Y ⟶ X) [IsFinite n] (f : X ⟶ B) [Smooth f] [IsProper f]
    (I : X.IdealSheafData) [IsFinite (I.subschemeι ≫ f)]
    (U : X.Opens) (hU : (U : Set X) = (I.support : Set X)ᶜ)
    (hAway : Etale (pullback.fst U.ι n)) :
    let D := (I.comap n).radical
    (∀ y : Y, n y ∈ I.support →
      ∃ (V W : Scheme.{u}) (j : V ⟶ Y) (i : W ⟶ V) (v : W ⟶ D.subscheme),
        IsOpenImmersion j ∧ y ∈ Set.range j ∧ IsPullback i v j D.subschemeι ∧
          Smooth (j ≫ n ≫ f) ∧ IsFiniteEtale (v ≫ D.subschemeι ≫ n ≫ f)) →
    Smooth (n ≫ f) ∧ IsProper (n ≫ f) ∧ IsFiniteEtale (D.subschemeι ≫ n ≫ f) := by
  intro D hCharts
  let : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{u}) (Q := RingHom.Smooth)
  let : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u}) (Q := RingHom.Etale)
  let : IsFinite (D.subschemeι ≫ n ≫ f) := isFinite_reduced_comap n f I
  have hSmooth : Smooth (n ≫ f) := by
    apply of_openNeighborhoods (P := @Smooth)
    intro y
    by_cases hy : n y ∈ I.support
    · obtain ⟨V, _, j, _, _, hj, hymem, _, hs, _⟩ := hCharts y hy
      exact ⟨V, j, hj, hymem, hs⟩
    · let j := pullback.snd U.ι n
      have hj : y ∈ Set.range j := by
        change y ∈ Set.range (pullback.snd U.ι n)
        rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι, hU]
        exact hy
      let : Etale (pullback.fst U.ι n) := hAway
      refine ⟨pullback U.ι n, j, inferInstance, hj, ?_⟩
      change Smooth (pullback.snd U.ι n ≫ n ≫ f)
      rw [← pullback.condition_assoc]
      infer_instance
  have hEtale : Etale (D.subschemeι ≫ n ≫ f) := by
    apply of_openNeighborhoods (P := @Etale)
    intro z
    have hz : n (D.subschemeι z) ∈ I.support := by
      have h := Set.mem_range_self z (f := D.subschemeι)
      rw [D.range_subschemeι, Scheme.IdealSheafData.support_radical,
        Scheme.IdealSheafData.support_comap] at h
      exact h
    obtain ⟨V, W, j, i, v, hj, hzmem, hv, _, he⟩ := hCharts (D.subschemeι z) hz
    let : IsOpenImmersion j := hj
    have hvOpen : IsOpenImmersion v :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) hv hj
    exact ⟨W, v, hvOpen, mem_range_snd_of_isPullback hv hzmem, he.toEtale⟩
  let : Etale (D.subschemeι ≫ n ≫ f) := hEtale
  exact ⟨hSmooth, inferInstance, by constructor⟩

end EtaleFundamentalGroups.Kummer
