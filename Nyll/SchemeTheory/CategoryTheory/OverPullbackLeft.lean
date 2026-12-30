/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Pullback in over categories using left projections

Use the native order of Picard-family fibre products. The two projection
laws determine every transition map and both functor laws.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Over

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

noncomputable section

/-- Pullback over the first factor, retaining the native objects `Limits.pullback c g.hom`.
The standard `Over.pullback c` uses the factors in the opposite order. -/
def pullbackLeft {X B : C} (c : X ⟶ B) : Over B ⥤ Over X where
  obj g := Over.mk (Limits.pullback.fst c g.hom)
  map {g h} k :=
    Over.homMk
      (Limits.pullback.map c g.hom c h.hom (𝟙 X) k.left (𝟙 B)
        ((Category.comp_id c).trans (Category.id_comp c).symm)
        ((Category.comp_id g.hom).trans (Over.w k).symm))
      (by
        simp only [Over.mk_hom]
        exact (Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _))
  map_id g := by
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext <;>
      simp only [Over.homMk_left, Over.id_left, Limits.pullback.map, Limits.pullback.lift_fst,
        Limits.pullback.lift_snd, Category.comp_id, Category.id_comp]
  map_comp {g h k} a b := by
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext <;>
      simp only [Over.comp_left, Over.homMk_left, Limits.pullback.map, Category.assoc,
        Limits.pullback.lift_fst, Limits.pullback.lift_snd, Category.comp_id,
        Limits.pullback.lift_snd_assoc]

@[simp]
theorem pullbackLeft_obj_left {X B : C} (c : X ⟶ B) (g : Over B) :
    ((pullbackLeft c).obj g).left = Limits.pullback c g.hom := rfl

@[simp]
theorem pullbackLeft_obj_hom {X B : C} (c : X ⟶ B) (g : Over B) :
    ((pullbackLeft c).obj g).hom = Limits.pullback.fst c g.hom := rfl

@[simp]
theorem pullbackLeft_map_left {X B : C} (c : X ⟶ B) {g h : Over B} (k : g ⟶ h) :
    ((pullbackLeft c).map k).left =
      Limits.pullback.map c g.hom c h.hom (𝟙 X) k.left (𝟙 B)
        ((Category.comp_id c).trans (Category.id_comp c).symm)
        ((Category.comp_id g.hom).trans (Over.w k).symm) := rfl

end

end CategoryTheory.Over
