/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

/-!
# Pullback along an isomorphism in a restricted over category

The original projections give the identity and inverse comparisons in the
category of objects and morphisms satisfying prescribed morphism properties.
-/

@[expose] public section

open CategoryTheory.Limits

namespace CategoryTheory.MorphismProperty

variable {C : Type*} [Category C] (P Q : MorphismProperty C) [Q.IsMultiplicative]
  [P.IsStableUnderBaseChange] [Q.IsStableUnderBaseChange] [HasPullbacks C]

/-- The first projection identifies pullback along the identity with the identity functor. -/
noncomputable def Over.pullbackId (X : C) : Over.pullback P Q (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun A ↦ by
      have h₁ := (IsPullback.of_hasPullback A.hom (𝟙 X)).isIso_fst_of_isIso
      exact Over.isoMk (@asIso _ _ _ _ _ h₁)
        (pullback.condition.trans (Category.comp_id _)))
    (fun f ↦ by
      apply Over.Hom.ext
      exact pullback.lift_fst _ _ _)

/-- Pullback along an isomorphism of base objects is an equivalence, with inverse given by
pullback along the inverse base map. -/
noncomputable def Over.pullbackIso {X Y : C} (e : X ≅ Y) : P.Over Q X ≌ P.Over Q Y := by
  let compare {U V : C} (a : U ⟶ V) (b : V ⟶ U) [IsIso a] [IsIso b]
      (h : a ≫ b = 𝟙 U) :
      Over.pullback P Q b ⋙ Over.pullback P Q a ≅ 𝟭 (P.Over Q U) :=
    NatIso.ofComponents
      (fun A ↦ by
        have h₁ := (IsPullback.of_hasPullback A.hom b).isIso_fst_of_isIso
        have h₂ := (IsPullback.of_hasPullback (pullback.snd A.hom b) a).isIso_fst_of_isIso
        exact Over.isoMk
          (@asIso _ _ _ _ _ h₂ ≪≫ @asIso _ _ _ _ _ h₁)
          (by
          change (pullback.fst (pullback.snd A.hom b) a ≫ pullback.fst A.hom b) ≫ A.hom =
            pullback.snd (pullback.snd A.hom b) a
          simp only [Category.assoc, pullback.condition, pullback.condition_assoc, h,
            Category.comp_id]))
      (fun f ↦ by
        apply Over.Hom.ext
        simp only [Comma.comp_left, Functor.comp_map, Over.isoMk_hom_left, Iso.trans_hom,
          asIso_hom, Over.pullback_map_left, Functor.id_map, Category.assoc]
        erw [pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst]
        rfl)
  exact Equivalence.mk (Over.pullback P Q e.inv) (Over.pullback P Q e.hom)
    (compare e.hom e.inv e.hom_inv_id).symm (compare e.inv e.hom e.inv_hom_id)

end CategoryTheory.MorphismProperty
