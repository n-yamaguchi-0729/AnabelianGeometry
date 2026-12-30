/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.FiniteEtale.BaseChange.PullbackComposition
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleOverLimit

/-!
# Native finite-etale morphisms descend along inverse limits

Stacks Tag 0BTV descends morphisms with the pullback composition
isomorphism. Changing the finite étale predicate preserves that isomorphism
and its recovery equation.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] finiteEtaleOverCategory finiteEtaleHasPullbacksAlong
  finiteEtaleIsStableUnderBaseChangeAlong

/-- The canonical comparison from a model pulled directly to the limit to
the same model pulled through a later stage. -/
def inverseLimitPullbackComparison
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    {i j : I} (h : j ⟶ i) :
    FiniteEtale.pullback (c.π.app i) ≅
      FiniteEtale.pullback (D.map h) ⋙ FiniteEtale.pullback (c.π.app j) :=
  MorphismProperty.Over.pullbackComp
    (P := (@IsFiniteEtale : MorphismProperty Scheme.{u})) (Q := ⊤)
    (c.π.app j) (D.map h) (c.π.app i) (c.w h).symm

/-- An arbitrary morphism between pulled-back finite-etale models descends
to a later original stage. Recovery uses the native pullback-composition
comparison, not a separate assumed compatibility. -/
theorem exists_inverse_limit_stage_hom
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i : I, CompactSpace (D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (i : I) (A B : FiniteEtale (D.obj i))
    (a : (FiniteEtale.pullback (c.π.app i)).obj A ⟶
      (FiniteEtale.pullback (c.π.app i)).obj B) :
    ∃ (j : I) (hji : j ⟶ i)
      (b : (FiniteEtale.pullback (D.map hji)).obj A ⟶
        (FiniteEtale.pullback (D.map hji)).obj B),
      (inverseLimitPullbackComparison D c hji).hom.app A ≫
          (FiniteEtale.pullback (c.π.app j)).map b =
        a ≫ (inverseLimitPullbackComparison D c hji).hom.app B := by
  let E := (equivStacks (D.obj i)).functor
  let a' : (finiteEtaleBaseChange (c.π.app i)).obj (E.obj A) ⟶
      (finiteEtaleBaseChange (c.π.app i)).obj (E.obj B) := (equivStacks c.pt).functor.map a
  obtain ⟨j, h, b, hb⟩ :=
    exists_finiteEtale_hom_model D c hc i (E.obj A) (E.obj B) a'
  refine ⟨j, h, (equivStacks (D.obj j)).inverse.map b, ?_⟩
  have hrec := congrArg (fun k => k ≫ (finiteEtaleLimitCompIso D c h).hom.app (E.obj B)) hb
  simp only [Category.assoc, Iso.inv_hom_id_app] at hrec
  exact congrArg (equivStacks c.pt).inverse.map hrec.symm

end AlgebraicGeometry.FiniteEtale
