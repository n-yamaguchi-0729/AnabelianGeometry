/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.AlgebraicGeometry.Scheme
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic

/-! # Relative points on a pullback and restricted multiplication -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace GoodReductionJacobian.RelativeGroupLaw

variable {S A B : Scheme.{u}}

/-- Both projections regarded as relative points over the second structure map. -/
def projections (g : A ⟶ S) (t : B ⟶ S) :
    SchemeHomOver (pullback.snd g t ≫ t) g × SchemeHomOver (pullback.snd g t ≫ t) t :=
  (SchemeHomOver.castBase pullback.condition ⟨pullback.fst g t, rfl⟩, ⟨pullback.snd g t, rfl⟩)

variable {R : Type u} [CommRing R] {J E : Scheme.{u}} {f : J ⟶ Spec (.of R)}
  (L : RelativeGroupLaw R f) (ι : E ⟶ J)

/-- The fibre product on which the action is defined. -/
abbrev actionSource (f : J ⟶ Spec (.of R)) (ι : E ⟶ J) :=
  pullback.snd (ι ≫ f) f ≫ f

/-- The first projection viewed as a point via the given map. -/
def actionFstPoint (_L : RelativeGroupLaw R f) (ι : E ⟶ J) : SchemeHomOver (actionSource f ι) f :=
  NeronModelInfra.schemeHomOverComp (projections (ι ≫ f) f).1 ⟨ι, rfl⟩

/-- The second projection viewed as a point of the group. -/
def actionSndPoint (_L : RelativeGroupLaw R f) (ι : E ⟶ J) : SchemeHomOver (actionSource f ι) f :=
  (projections (ι ≫ f) f).2

@[simp] theorem actionFstPoint_coe : (L.actionFstPoint ι).val = pullback.fst (ι ≫ f) f ≫ ι :=
  NeronModelInfra.schemeHomOverComp_coe (projections (ι ≫ f) f).1 (e := f) ⟨ι, rfl⟩

@[simp] theorem actionSndPoint_coe : (L.actionSndPoint ι).val = pullback.snd (ι ≫ f) f := rfl

/-- The action as a point over the test scheme, before forgetting its triangle. -/
def actionPoint : SchemeHomOver (actionSource f ι) f :=
  let _ := L.pointGroup (actionSource f ι)
  L.actionFstPoint ι * L.actionSndPoint ι

/-- The action morphism induced by multiplication. -/
def action : pullback (ι ≫ f) f ⟶ J := (L.actionPoint ι).val

theorem action_def :
    L.action ι = (L.mul (actionSource f ι) (L.actionFstPoint ι) (L.actionSndPoint ι)).val := rfl

theorem action_over : L.action ι ≫ f = actionSource f ι := (L.actionPoint ι).property

end GoodReductionJacobian.RelativeGroupLaw

end
