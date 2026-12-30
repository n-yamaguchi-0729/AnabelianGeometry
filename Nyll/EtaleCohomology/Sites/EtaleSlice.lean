/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Sites.EtaleRestriction
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Yoneda
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineAnalogProper.Gabber.ZariskiLocalConstancy

/-!
# Representability and abelian sheaves on slices of the small étale site
-/

@[expose] public section

open Stacks.EtaleCohomology (overSmallEtaleEquivalence)

open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v

namespace EtaleCohomology

variable {X : Scheme.{u}} (U : X.Etale)

/-- An actual ordinary local representation induces a representation on the
slice of the original small étale category. -/
def representableByEtaleSlice (F : X.Etaleᵒᵖ ⥤ Type v) (W : U.left.Etale)
    (h : ((smallEtaleCompose U.hom).op ⋙ F).RepresentableBy W) :
    ((Over.forget U).op ⋙ F).RepresentableBy ((overSmallEtaleEquivalence U).inverse.obj W) := by
  let E := overSmallEtaleEquivalence U
  let r : (E.functor.op ⋙ ((smallEtaleCompose U.hom).op ⋙ F)).RepresentableBy
      (E.inverse.obj W) :=
    { homEquiv := ((E.toAdjunction.homEquiv _ W).symm).trans h.homEquiv
      homEquiv_comp := fun {T S} a b => by
        change h.homEquiv ((E.toAdjunction.homEquiv T W).symm (a ≫ b)) = _
        rw [Adjunction.homEquiv_naturality_left_symm]
        exact h.homEquiv_comp (E.functor.map a) ((E.toAdjunction.homEquiv S W).symm b) }
  let e : E.functor ⋙ smallEtaleCompose U.hom ≅ Over.forget U := by
    change E.functor ⋙ (E.inverse ⋙ Over.forget U) ≅ Over.forget U
    exact (Functor.associator E.functor E.inverse (Over.forget U)).symm ≪≫
      Functor.isoWhiskerRight E.unitIso.symm (Over.forget U) ≪≫
        Functor.leftUnitor (Over.forget U)
  exact r.ofIso ((Functor.associator E.functor.op (smallEtaleCompose U.hom).op F).symm ≪≫
    Functor.isoWhiskerRight (NatIso.op e.symm) F)

/-- Abelian sheaves on the localized small site are the actual small étale
abelian sheaves on the étale scheme. -/
def etaleSliceAbelianSheafEquivalence :
    Sheaf (X.smallEtaleTopology.over U) AddCommGrpCat.{u} ≌
      Sheaf U.left.smallEtaleTopology AddCommGrpCat.{u} :=
  (overSmallEtaleEquivalence U).sheafCongr (X.smallEtaleTopology.over U)
    U.left.smallEtaleTopology AddCommGrpCat.{u}

end EtaleCohomology
