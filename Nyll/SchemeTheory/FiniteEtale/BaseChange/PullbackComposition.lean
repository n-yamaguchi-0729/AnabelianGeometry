/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleRestriction

/-!
# Projection formulas for canonical finite étale pullback composition

These scheme-level formulas are shared by geometric descent and pointed
fundamental-group comparison.  They retain the actual chosen pullbacks.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.FiniteEtale

universe u

attribute [local instance] finiteEtaleOverCategory finiteEtaleHasPullbacksAlong
  finiteEtaleIsStableUnderBaseChangeAlong

variable {W X Y Z : Scheme.{u}}

/-- The forward composition comparison preserves the projection to the
original cover, with a specified composite morphism. -/
theorem pullbackComp_hom_app_left_fst_fst
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (m : X ⟶ Z) (hm : m = f ≫ g) (A : FiniteEtale Z) :
    ((MorphismProperty.Over.pullbackComp
      (P := @IsFiniteEtale) (Q := ⊤) f g m hm).hom.app A).left ≫
      Limits.pullback.fst (Limits.pullback.snd A.hom g) f ≫
      Limits.pullback.fst A.hom g = Limits.pullback.fst A.hom m := by
  exact finiteEtaleBaseChangeComp_hom_app_left_proj f g m hm ((equivStacks Z).functor.obj A)

/-- The inverse comparison between a composite and an iterated pullback
preserves the projection to the original covering scheme. -/
theorem pullbackComp_inv_app_left_fst
    (f : X ⟶ Y) (g : Y ⟶ Z) (m : X ⟶ Z) (hm : m = f ≫ g)
    (A : FiniteEtale Z) :
    ((MorphismProperty.Over.pullbackComp
        (P := @IsFiniteEtale) (Q := ⊤) f g m hm).inv.app A).left ≫
        Limits.pullback.fst A.hom m =
      Limits.pullback.fst (Limits.pullback.snd A.hom g) f ≫
        Limits.pullback.fst A.hom g := by
  let e := (MorphismProperty.Over.pullbackComp
    (P := @IsFiniteEtale) (Q := ⊤) f g m hm).app A
  let L := FiniteEtale.forget X ⋙ Over.forget X
  apply (L.mapIso e).inv_comp_eq.mpr
  exact (pullbackComp_hom_app_left_fst_fst f g m hm A).symm

/-- The inverse comparison preserves the projection to the new base. -/
theorem pullbackComp_inv_app_left_snd
    (f : X ⟶ Y) (g : Y ⟶ Z) (m : X ⟶ Z) (hm : m = f ≫ g)
    (A : FiniteEtale Z) :
    ((MorphismProperty.Over.pullbackComp
        (P := @IsFiniteEtale) (Q := ⊤) f g m hm).inv.app A).left ≫
        Limits.pullback.snd A.hom m =
      Limits.pullback.snd (Limits.pullback.snd A.hom g) f := by
  exact MorphismProperty.Over.w ((MorphismProperty.Over.pullbackComp
    (P := @IsFiniteEtale) (Q := ⊤) f g m hm).inv.app A)

/-- Associativity of base change with all intermediate composites specified. -/
theorem pullbackCone_composition
    {L X Y Z : Scheme.{u}} (p : L ⟶ X) (q : L ⟶ Y) (r : L ⟶ Z)
    (f : Y ⟶ X) (g : Z ⟶ Y) (h : Z ⟶ X)
    (hp : p = q ≫ f) (hq : q = r ≫ g) (hh : h = g ≫ f)
    (hpr : p = r ≫ h) :
    MorphismProperty.Over.pullbackComp
        (P := @IsFiniteEtale) (Q := ⊤) r h p hpr ≪≫
      Functor.isoWhiskerRight
        (MorphismProperty.Over.pullbackComp
          (P := @IsFiniteEtale) (Q := ⊤) g f h hh) (pullback r) ≪≫
      Functor.associator (pullback f) (pullback g) (pullback r) =
    MorphismProperty.Over.pullbackComp
        (P := @IsFiniteEtale) (Q := ⊤) q f p hp ≪≫
      Functor.isoWhiskerLeft (pullback f)
        (MorphismProperty.Over.pullbackComp
          (P := @IsFiniteEtale) (Q := ⊤) r g q hq) := by
  let l := finiteEtaleBaseChangeComp r h p hpr ≪≫
    Functor.isoWhiskerRight (finiteEtaleBaseChangeComp g f h hh) (finiteEtaleBaseChange r) ≪≫
    Functor.associator (finiteEtaleBaseChange f) (finiteEtaleBaseChange g)
      (finiteEtaleBaseChange r)
  let t := finiteEtaleBaseChangeComp q f p hp ≪≫
    Functor.isoWhiskerLeft (finiteEtaleBaseChange f) (finiteEtaleBaseChangeComp r g q hq)
  have hl : l.hom ≫ t.inv = 𝟙 _ := by
    simpa only [l, t, Iso.trans_hom, Iso.trans_inv, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_inv, Category.assoc, eqToHom_refl] using
      finiteEtaleBaseChangeComp_assoc r g f h hh q hq p hpr hp
  have he : l.hom = t.hom := (t.comp_inv_eq.mp hl).trans (Category.id_comp _)
  apply Iso.ext
  apply NatTrans.ext
  funext A
  exact congrArg (equivStacks L).inverse.map
    (NatTrans.congr_app he ((equivStacks X).functor.obj A))

end AlgebraicGeometry.FiniteEtale
