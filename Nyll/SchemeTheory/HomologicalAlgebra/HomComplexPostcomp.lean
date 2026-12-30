/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.HomologicalAlgebra.HomFromSingle
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.LeftHomology
public import StacksFrontier.Homology.HomComplex.RHom

/-!
# Actual postcomposition on Hom-complex cohomology

The postcomposition maps from Stacks act on the existing cocycles and
cohomology classes. For a single source object, the cohomology-class map agrees
with the native homology map of the Hom complex.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory Limits CochainComplex HomComplex

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {L M : CochainComplex C ℤ} (φ : L ⟶ M) (n : ℤ)

variable [HasZeroObject C] (A : C)

private def homFromSinglePostcompHomologyData :
    ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor AddCommGrpCat.{v} (ComplexShape.up ℤ) n).map
        ((homFromSingleFunctor A).map φ))
      (leftHomologyData ((CochainComplex.singleFunctor C 0).obj A) L n)
      (leftHomologyData ((CochainComplex.singleFunctor C 0).obj A) M n) := by
  let K := (CochainComplex.singleFunctor C 0).obj A
  let SL : ShortComplex AddCommGrpCat.{v} :=
    (HomComplex K L).sc n
  let SM : ShortComplex AddCommGrpCat.{v} :=
    (HomComplex K M).sc n
  let hL : SL.LeftHomologyData :=
    leftHomologyData K L n
  let hM : SM.LeftHomologyData :=
    leftHomologyData K M n
  let f : SL ⟶ SM :=
    (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{v} (ComplexShape.up ℤ) n).map
      ((homFromSingleFunctor A).map φ)
  change ShortComplex.LeftHomologyMapData f hL hM
  let c : hL.K ⟶ hM.K := AddCommGrpCat.ofHom (cocyclePostcompAddMonoidHom K φ n)
  have hi : c ≫ hM.i = hL.i ≫ f.τ₂ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    rfl
  refine
    { φK := c
      φH := AddCommGrpCat.ofHom (cohomologyClassPostcomp K φ n)
      commi := hi
      commf' := ?_
      commπ := ?_ }
  · let d : ShortComplex.LeftHomologyMapData f hL hM := default
    have hc : c = d.φK := (cancel_mono hM.i).mp (hi.trans d.commi.symm)
    exact (congrArg (fun t : hL.K ⟶ hM.K => hL.f' ≫ t) hc).trans d.commf'
  · apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    exact cohomologyClassPostcomp_mk K φ n z

/-- The original Hom-complex homology/class comparison preserves the
native homology map of actual postcomposition. -/
theorem homologyAddEquiv_homFromSingle_postcomp
    (z : ((homFromSingleFunctor A).obj L).homology n) :
    homologyAddEquiv ((CochainComplex.singleFunctor C 0).obj A) M n
      (HomologicalComplex.homologyMap ((homFromSingleFunctor A).map φ) n z) =
    cohomologyClassPostcomp ((CochainComplex.singleFunctor C 0).obj A) φ n
      (homologyAddEquiv ((CochainComplex.singleFunctor C 0).obj A) L n z) :=
  ConcreteCategory.congr_hom
    (homFromSinglePostcompHomologyData φ n A).homologyMap_comm z

end CochainComplex.HomComplex
