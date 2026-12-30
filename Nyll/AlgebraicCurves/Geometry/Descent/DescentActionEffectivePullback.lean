/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Nyll.AlgebraicCurves.Geometry.Descent.DescentAction

/-! # Descent along a flat quotient with prescribed kernel pair -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem _root_.AlgebraicGeometry.DescentAction.effective_of_isPullback_of_flat_surjective
    {S S' : Scheme.{u}} (s : S' ⟶ S) {X' : Scheme.{u}} {x' : X' ⟶ S'} (A : DescentAction s x')
    {Y : Scheme.{u}} (p : X' ⟶ Y) [Flat p] [Surjective p] [QuasiCompact p]
    (w : pullback.fst (x' ≫ s) s ≫ p = A.act ≫ p)
    (hR : IsPullback (pullback.fst (x' ≫ s) s) A.act p p)
    (f : Y ⟶ S) (hpf : p ≫ f = x' ≫ s) :
    ∃ (e : pullback f s ≅ X') (he : e.hom ≫ x' = pullback.snd f s),
      e.inv = pullback.lift p x' hpf ∧
      pullback.map (pullback.snd f s ≫ s) s (x' ≫ s) s e.hom (𝟙 S') (𝟙 S)
          (by rw [Category.comp_id, ← Category.assoc, he])
          (by rw [Category.comp_id, Category.id_comp]) ≫ A.act =
        (DescentAction.canonical s f).act ≫ e.hom := by
  let u := pullback.lift p x' hpf
  let a := pullback.fst (x' ≫ s) s
  let b := pullback.fst f s
  let v := A.act ≫ u
  have left : u ≫ pullback.fst f s = p := pullback.lift_fst _ _ _
  have right : u ≫ pullback.snd f s = x' := pullback.lift_snd _ _ _
  have cover : IsPullback a v p b := by
    have outer : IsPullback a (v ≫ pullback.snd f s) (p ≫ f) s := by
      unfold v
      rw [Category.assoc, right, A.act_comp, hpf]
      exact IsPullback.of_hasPullback _ _
    apply outer.of_bot _ (IsPullback.of_hasPullback f s)
    exact w.trans (by rw [Category.assoc, left])
  have trivial : IsPullback (𝟙 _) A.act v u := by
    have rectangle : IsPullback (𝟙 _ ≫ a) A.act p (u ≫ b) := by
      unfold b
      rw [Category.id_comp, left]
      exact hR
    exact rectangle.of_right (Category.id_comp v) cover
  have fpqc : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) v :=
    ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) cover inferInstance,
      MorphismProperty.of_isPullback (P := @Flat) cover inferInstance⟩,
      MorphismProperty.of_isPullback (P := @QuasiCompact) cover inferInstance⟩
  have : IsIso u := (MorphismProperty.isomorphisms.iff _).mp
    (MorphismProperty.of_isPullback_of_descendsAlong
      (P := MorphismProperty.isomorphisms Scheme.{u}) trivial fpqc
      ((MorphismProperty.isomorphisms.iff _).mpr inferInstance))
  have over : inv u ≫ x' = pullback.snd f s := by rw [IsIso.inv_comp_eq, right]
  refine ⟨(asIso u).symm, over, rfl, ?_⟩
  change _ = DescentAction.flipMap s f ≫ inv u
  rw [IsIso.eq_comp_inv, Category.assoc]
  apply pullback.hom_ext
  · have back : inv u ≫ p = pullback.fst f s := by rw [IsIso.inv_comp_eq, left]
    rw [Category.assoc, Category.assoc, left, ← w, DescentAction.flipMap_fst]
    unfold pullback.map
    rw [pullback.lift_fst_assoc]
    exact congrArg (pullback.fst (pullback.snd f s ≫ s) s ≫ ·) back
  · rw [Category.assoc, Category.assoc, right, A.act_comp, DescentAction.flipMap_snd]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
