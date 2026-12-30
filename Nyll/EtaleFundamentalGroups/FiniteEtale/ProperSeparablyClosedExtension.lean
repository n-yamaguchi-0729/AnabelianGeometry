/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperResiduallyTrivial
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TopologicalInvarianceFundamental.UniversalHomeomorphismEquivalence

/-!
# Proper comparison for separably closed coefficient fields

Extend the target field to its algebraic closure. The Stacks comparison (Tag 0A49)
applies directly to the composite extension. The last step is purely
inseparable, so cancellation gives the equivalence for the original
projection between separably closed fields.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- The comparison holds for the actual morphisms of any cartesian field
extension square, including pullbacks formed inside a larger base scheme. -/
theorem pullback_isEquivalence_of_isProper_of_isSepClosed_field_square
    (k K : Type u) [Field k] [IsSepClosed k] [Field K] [IsSepClosed K]
    (ι : k →+* K) {P X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (q : P ⟶ X) (r : P ⟶ Spec (CommRingCat.of K))
    (h : IsPullback q r f (Spec.map (CommRingCat.ofHom ι))) :
    (pullback q).IsEquivalence := by
  let : Algebra k K := ι.toAlgebra
  let L := AlgebraicClosure K
  let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let a := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hab : (finiteEtaleBaseChange (Limits.pullback.fst f (a ≫ b))).IsEquivalence := by
    have hfac : a ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
      dsimp only [a, b]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    rw [hfac]
    exact isEquivalence_finiteEtaleBaseChange_specMap_algebraMap_of_isSepClosed (K := L) f
  have hb := isEquivalence_finiteEtaleBaseChange_pullback_fst_of_comp f b a hab
    (finiteEtaleBaseChange_pullbackFst_specMap_algebraMap_isEquivalence K L
      (Limits.pullback.snd f b))
  have hq : (finiteEtaleBaseChange q).IsEquivalence := by
    rw [← h.isoPullback_hom_fst]
    exact isEquivalence_finiteEtaleBaseChange_isIso_comp h.isoPullback.hom _ hb
  change ((equivStacks X).functor ⋙ finiteEtaleBaseChange q ⋙ (equivStacks P).inverse).IsEquivalence
  infer_instance

end AlgebraicGeometry.FiniteEtale
