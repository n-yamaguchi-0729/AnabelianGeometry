/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.EtaleRestriction
public import Nyll.EtaleCohomology.Sites.ZariskiGlobalSections
public import Nyll.EtaleCohomology.Sites.ZariskiRestriction
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Local equality of original étale H⁰ classes

The actual terminal-section equivalence and the actual top-open
isomorphism identify Zariski-local equality with equality in native H⁰.
This applies to the original unit quotients without changing their
cohomology groups or their maps.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace EtaleCohomology

attribute [local instance] smallEtaleGrothendieck

/-- Two actual H⁰ classes agree if their actual terminal sections agree
on an open neighborhood of every point. -/
theorem etaleAbelianH0_ext_zariski
    (X : Scheme.{u}) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (a b : Sheaf.H.{u} F 0)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      let hT := MorphismProperty.Over.mkIdTerminal
        (show MorphismProperty Scheme.{u} from @Etale) X
      F.obj.map (hT.from ((opensToEtale X).obj U)).op
          (Sheaf.H.equiv₀.{u} F hT a) =
        F.obj.map (hT.from ((opensToEtale X).obj U)).op
          (Sheaf.H.equiv₀.{u} F hT b)) : a = b := by
  let hT := MorphismProperty.Over.mkIdTerminal
    (show MorphismProperty Scheme.{u} from @Etale) X
  let e := etaleZariskiGlobalSectionsIso X AddCommGrpCat.{u} F
  let ZF : TopCat.Sheaf AddCommGrpCat.{u} X :=
    (etaleZariskiRestriction X AddCommGrpCat.{u}).obj F
  let sa := Sheaf.H.equiv₀.{u} F hT a
  let sb := Sheaf.H.equiv₀.{u} F hT b
  have hz : e.inv sa = e.inv sb := by
    apply TopCat.Presheaf.IsSheaf.section_ext ZF.property
    intro x hx
    obtain ⟨U, hxU, hU⟩ := h x
    refine ⟨U, le_top, hxU, ?_⟩
    have hres : e.inv ≫ ZF.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op =
        F.obj.map (hT.from ((opensToEtale X).obj U)).op := by
      refine (etaleZariskiGlobalSectionsIso_inv_restrict X AddCommGrpCat.{u} F U).trans ?_
      exact congrArg (fun j : (opensToEtale X).obj U ⟶ Scheme.Etale.mk (𝟙 X) =>
        F.obj.map j.op) (hT.hom_ext _ _)
    exact (ConcreteCategory.congr_hom hres sa).trans
      (hU.trans (ConcreteCategory.congr_hom hres sb).symm)
  apply (Sheaf.H.equiv₀.{u} F hT).injective
  have ha : e.hom (e.inv sa) = sa := ConcreteCategory.congr_hom e.inv_hom_id sa
  have hb : e.hom (e.inv sb) = sb := ConcreteCategory.congr_hom e.inv_hom_id sb
  exact ha.symm.trans ((congrArg e.hom hz).trans hb)

end EtaleCohomology
