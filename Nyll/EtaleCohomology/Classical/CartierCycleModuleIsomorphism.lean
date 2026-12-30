/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.CartierCycleClass
public import Nyll.EtaleCohomology.Classical.GenericUnitCohomology
public import Nyll.EtaleCohomology.Classical.GenericUnitRationalSections
public import Nyll.EtaleCohomology.Classical.MultiplicativeGroupPushforward
public import Nyll.EtaleCohomology.Classical.ZariskiH0Ext
public import Nyll.SchemeTheory.Sheaves.IdealModuleLocalGenerators
public import Nyll.SchemeTheory.Sheaves.IdealModuleRationalComparison
public import Nyll.SchemeTheory.Sheaves.IdealSheafModule
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-!
# Sections of the generic point unit quotient
-/

@[expose] public section

noncomputable section

universe u

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open AlgebraicGeometry CategoryTheory Abelian Limits Opposite

namespace EtaleCohomology

/-- The actual H⁰ image of a global rational unit evaluates to its
original quotient section on every object of the small étale site. -/
theorem genericPointUnitQuotientH0_section
    (X : Scheme.{u}) [IsIntegral X] (a : Additive X.functionFieldˣ) (V : X.Etale) :
    let hT := MorphismProperty.Over.mkIdTerminal
      (show MorphismProperty Scheme.{u} from @Etale) X
    (etaleGenericUnitQuotient X).obj.map (hT.from V).op
      (Sheaf.H.equiv₀.{u} (etaleGenericUnitQuotient X) hT
        (Sheaf.H.map (etaleGenericUnitShortComplex X).g 0
          ((genericPointUnitsH0Equiv X).symm a))) =
      genericPointRationalUnitQuotientSection X V a := by
  intro hT
  let B : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
    (etaleAbelianPushforward (X.fromSpecStalk (genericPoint X))).obj
      (etaleMultiplicativeGroupSheaf (Spec (.of X.functionField)))
  let Q : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} := etaleGenericUnitQuotient X
  let π : B ⟶ Q := (etaleGenericUnitShortComplex X).g
  let b : Sheaf.H.{u} B 0 := (genericPointUnitsH0Equiv X).symm a
  have he : Sheaf.H.equiv₀.{u} Q hT (Sheaf.H.map π 0 b) =
      π.hom.app (op (Scheme.Etale.mk (𝟙 X))) (Sheaf.H.equiv₀.{u} B hT b) :=
    (Sheaf.H.equiv₀_naturality.{u} (J := X.smallEtaleTopology)
      (F := B) (G := Q) hT π b).symm
  have hn : Q.obj.map (hT.from V).op
        (π.hom.app (op (Scheme.Etale.mk (𝟙 X))) (Sheaf.H.equiv₀.{u} B hT b)) =
      π.hom.app (op V) (B.obj.map (hT.from V).op (Sheaf.H.equiv₀.{u} B hT b)) :=
    (ConcreteCategory.congr_hom (π.hom.naturality (hT.from V).op)
      (Sheaf.H.equiv₀.{u} B hT b)).symm
  have hr : B.obj.map (hT.from V).op (Sheaf.H.equiv₀.{u} B hT b) =
      rationalUnitDirectImageSection (X.fromSpecStalk (genericPoint X)) V a :=
    (genericPointUnitsH0Equiv_section X b V).trans
      (congrArg
        (fun c : Additive X.functionFieldˣ =>
          rationalUnitDirectImageSection (X.fromSpecStalk (genericPoint X)) V c)
        ((genericPointUnitsH0Equiv X).apply_symm_apply a))
  exact (congrArg
    (fun z : Q.obj.obj (op (Scheme.Etale.mk (𝟙 X))) =>
      Q.obj.map (hT.from V).op z) he).trans
      (hn.trans (congrArg (fun z : B.obj.obj (op V) => π.hom.app (op V) z) hr))

end EtaleCohomology
