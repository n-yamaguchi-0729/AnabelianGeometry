/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-! # Marked isomorphisms at a specified coefficient point -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- Two base changes admit an isomorphism taking the first marked point
to the second. The common Cartesian chart keeps both projections explicit. -/
@[expose] def MarkedIsomorphismAt
    {B C D S : Scheme.{u}} (c : C ⟶ B) (d : D ⟶ B)
    (s : S ⟶ B) (x : S ⟶ C) (y : S ⟶ D) : Prop :=
  ∃ (P : Scheme.{u}) (p : P ⟶ S) (a : P ⟶ C) (b : P ⟶ D) (t : S ⟶ P),
    IsPullback p a s c ∧ IsPullback p b s d ∧
      t ≫ p = 𝟙 S ∧ t ≫ a = x ∧ t ≫ b = y

namespace MarkedIsomorphismAt

variable {B C D S R C' D' : Scheme.{u}} {c : C ⟶ B} {d : D ⟶ B}
    {s : S ⟶ B} {x : S ⟶ C} {y : S ⟶ D}

/-- Extend the coefficient point, pulling back the common chart. -/
theorem comp (h : MarkedIsomorphismAt c d s x y) (r : R ⟶ S) :
    MarkedIsomorphismAt c d (r ≫ s) (r ≫ x) (r ≫ y) := by
  obtain ⟨P, p, a, b, t, ha, hb, ht, hx, hy⟩ := h
  let q := IsPullback.of_hasPullback r p
  let u := pullback.lift (𝟙 R) (r ≫ t)
    (show (𝟙 R) ≫ r = (r ≫ t) ≫ p by
      rw [Category.id_comp, Category.assoc, ht, Category.comp_id])
  have hu : u ≫ pullback.snd r p = r ≫ t := pullback.lift_snd ..
  refine ⟨_, _, _, _, u, q.paste_vert ha, q.paste_vert hb, pullback.lift_fst .., ?_, ?_⟩
  · rw [← Category.assoc, hu, Category.assoc, hx]
  · rw [← Category.assoc, hu, Category.assoc, hy]

/-- A global isomorphism carrying a point to another point supplies the
correspondence at their common base. -/
theorem of_iso (F : C ≅ D) (hF : F.hom ≫ d = c) (hx : x ≫ c = s)
    (hy : x ≫ F.hom = y) : MarkedIsomorphismAt c d s x y := by
  let q := IsPullback.of_hasPullback s c
  let t := pullback.lift (𝟙 S) x ((Category.id_comp s).trans hx.symm)
  have h : IsPullback c F.hom (𝟙 B) d :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id c).trans hF.symm⟩
  have h' : IsPullback (pullback.fst s c) (pullback.snd s c ≫ F.hom) s d := by
    have h'' := q.paste_vert h
    rwa [Category.comp_id] at h''
  have ht : t ≫ pullback.snd s c = x := pullback.lift_snd ..
  exact ⟨_, _, _, _, t, q, h', pullback.lift_fst .., ht,
    by rw [← Category.assoc, ht, hy]⟩

/-- Displaying both families in Cartesian models preserves and reflects the
existence of an isomorphism at an arbitrary coefficient point. -/
theorem baseChange_iff
    {r : R ⟶ B} {c' : C' ⟶ R} {d' : D' ⟶ R} {u : C' ⟶ C} {v : D' ⟶ D}
    (hc : IsPullback c' u r c) (hd : IsPullback d' v r d)
    {s' : S ⟶ R} {x' : S ⟶ C'} {y' : S ⟶ D'}
    (hx' : x' ≫ c' = s') (hy' : y' ≫ d' = s') :
    MarkedIsomorphismAt c' d' s' x' y' ↔
      MarkedIsomorphismAt c d (s' ≫ r) (x' ≫ u) (y' ≫ v) := by
  constructor
  · rintro ⟨P, p, a, b, t, ha, hb, ht, hx, hy⟩
    refine ⟨_, _, _, _, t, ha.paste_vert hc, hb.paste_vert hd, ht, ?_, ?_⟩
    · rw [← Category.assoc, hx]
    · rw [← Category.assoc, hy]
  · rintro ⟨P, p, a, b, t, ha, hb, ht, hx, hy⟩
    refine ⟨_, _, _, _, t, ha.of_bot' hc, hb.of_bot' hd, ht, ?_, ?_⟩
    · apply hc.hom_ext
      · rw [Category.assoc, hc.lift_fst, ← Category.assoc, ht, Category.id_comp, hx']
      · rw [Category.assoc, hc.lift_snd, hx]
    · apply hd.hom_ext
      · rw [Category.assoc, hd.lift_fst, ← Category.assoc, ht, Category.id_comp, hy']
      · rw [Category.assoc, hd.lift_snd, hy]

/-- Recover the isomorphism on the two literal pullbacks. -/
theorem exists_iso (h : MarkedIsomorphismAt c d s x y)
    (t : S ⟶ pullback s c) (ht : t ≫ pullback.fst s c = 𝟙 S)
    (hx : t ≫ pullback.snd s c = x) :
    ∃ F : pullback s c ≅ pullback s d, F.hom ≫ pullback.fst s d = pullback.fst s c ∧
      t ≫ F.hom ≫ pullback.snd s d = y := by
  obtain ⟨P, p, a, b, z, ha, hb, hz, hza, hzb⟩ := h
  have he : z ≫ ha.isoPullback.hom = t := by
    apply pullback.hom_ext
    · rw [Category.assoc, ha.isoPullback_hom_fst, hz, ht]
    · rw [Category.assoc, ha.isoPullback_hom_snd, hza, hx]
  refine ⟨ha.isoPullback.symm ≪≫ hb.isoPullback, ?_, ?_⟩
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hb.isoPullback_hom_fst,
      ha.isoPullback_inv_fst]
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hb.isoPullback_hom_snd, ← he,
      Category.assoc, Iso.hom_inv_id_assoc, hzb]

end MarkedIsomorphismAt

end AlgebraicGeometry
