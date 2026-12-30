/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # Base change of a fibre product -/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- The canonical comparison from a base-changed fibre product to the fibre product of the
two base changes is an isomorphism. -/
theorem isIso_lift_baseChange_fst_baseChange_snd {S S' Z X : C}
    (z : Z ⟶ S) (f : X ⟶ S) (ι : S' ⟶ S) :
    let p := pullback.fst (pullback.fst z f ≫ z) ι
    let q := pullback.snd (pullback.fst z f ≫ z) ι
    let a : pullback (pullback.fst z f ≫ z) ι ⟶ pullback z ι :=
      pullback.lift (p ≫ pullback.fst z f) q (by
        rw [Category.assoc]
        exact pullback.condition)
    let b : pullback (pullback.fst z f ≫ z) ι ⟶ pullback f ι :=
      pullback.lift (p ≫ pullback.snd z f) q (by
        rw [Category.assoc, ← pullback.condition (f := z) (g := f)]
        exact pullback.condition)
    IsIso (pullback.lift a b (by simp only [a, b, pullback.lift_snd]) :
      pullback (pullback.fst z f ≫ z) ι ⟶ pullback (pullback.snd z ι) (pullback.snd f ι)) := by
  intro p q a b
  have ha₁ : a ≫ pullback.fst z ι = p ≫ pullback.fst z f := pullback.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd z ι = q := pullback.lift_snd _ _ _
  have hb₁ : b ≫ pullback.fst f ι = p ≫ pullback.snd z f := pullback.lift_fst _ _ _
  have hb₂ : b ≫ pullback.snd f ι = q := pullback.lift_snd _ _ _
  have hOuter : IsPullback (b ≫ pullback.snd f ι) p ι (pullback.snd z f ≫ f) := by
    rw [hb₂, ← pullback.condition (f := z) (g := f)]
    exact (IsPullback.of_hasPullback (pullback.fst z f ≫ z) ι).flip
  have hLeft : IsPullback p b (pullback.snd z f) (pullback.fst f ι) :=
    (hOuter.of_right hb₁ (IsPullback.of_hasPullback f ι).flip).flip
  have hRectangle : IsPullback (a ≫ pullback.fst z ι) b z (pullback.snd f ι ≫ ι) := by
    rw [ha₁, ← pullback.condition (f := f) (g := ι)]
    exact hLeft.paste_horiz (IsPullback.of_hasPullback z f)
  have hSquare : IsPullback a b (pullback.snd z ι) (pullback.snd f ι) :=
    hRectangle.of_right (ha₂.trans hb₂.symm) (IsPullback.of_hasPullback z ι)
  change IsIso (pullback.lift a b hSquare.w)
  have he : pullback.lift a b hSquare.w = hSquare.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, IsPullback.isoPullback_hom_fst]
    · rw [pullback.lift_snd, IsPullback.isoPullback_hom_snd]
  rw [he]
  infer_instance

end CategoryTheory.Limits
