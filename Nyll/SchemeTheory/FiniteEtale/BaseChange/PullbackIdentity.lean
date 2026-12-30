/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.FiniteEtale.BaseChange.PullbackComposition
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleRestriction

/-!
# Identity coherence for the actual finite étale pullback

The identity comparison uses the first projection of the chosen pullback.
The Stacks right unitor identity gives its compatibility with every cone leg.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.FiniteEtale

universe u

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

/-- Pullback along the identity is identified by the original first projection. -/
def pullbackIdSchemeIso {A X : Scheme.{u}} (f : A ⟶ X) :
    Limits.pullback f (𝟙 X) ≅ A :=
  asIso (Limits.pullback.fst f (𝟙 X))

/-- The canonical comparison between pullback by the identity and the
identity functor on finite étale covers. -/
def pullbackIdIso (X : Scheme.{u}) : pullback (𝟙 X) ≅ 𝟭 (FiniteEtale X) :=
  NatIso.ofComponents
    (fun A ↦
      MorphismProperty.Over.isoMk (pullbackIdSchemeIso A.hom)
        (Limits.pullback.condition.trans (Category.comp_id _)))
    (fun f ↦ by
      apply MorphismProperty.Over.Hom.ext
      exact Limits.pullback.lift_fst _ _ _)

/-- Composing the canonical cone comparison with the identity comparison
does not change pullback along that cone leg. -/
theorem pullbackComp_id_coherence {X Y : Scheme.{u}} (p : X ⟶ Y) :
    MorphismProperty.Over.pullbackComp
        (P := @IsFiniteEtale) (Q := ⊤) p (𝟙 Y) p (Category.comp_id p).symm ≪≫
      Functor.isoWhiskerRight (pullbackIdIso Y) (pullback p) ≪≫
      Functor.leftUnitor (pullback p) = Iso.refl (pullback p) := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  have h := finiteEtaleBaseChangeComp_id_right p (𝟙 Y) rfl p (Category.comp_id p).symm
  rw [eqToIso_refl, Iso.refl_trans, eqToHom_refl] at h
  exact congrArg (equivStacks X).inverse.map
    (NatTrans.congr_app h ((equivStacks Y).functor.obj A))

end AlgebraicGeometry.FiniteEtale
