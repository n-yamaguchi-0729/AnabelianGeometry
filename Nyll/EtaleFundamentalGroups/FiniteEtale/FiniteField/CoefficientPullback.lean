/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # The coefficient map and its cartesian square -/

@[expose] public section

noncomputable section
open CategoryTheory Limits AlgebraicGeometry
universe u
namespace EtaleFundamentalGroups

variable {T T' S : Scheme.{u}} (φ : T' ⟶ T) (f : S ⟶ T)

/-- The literal coefficient extension of a map to the base scheme. -/
abbrev coefficientModelMap {A : Scheme.{u}} (a : A ⟶ S) :
    pullback φ (a ≫ f) ⟶ pullback φ f :=
  pullback.lift (pullback.fst φ (a ≫ f)) (pullback.snd φ (a ≫ f) ≫ a)
    (by rw [Category.assoc]; exact pullback.condition)

/-- The coefficient map is the base change of the map to the original scheme. -/
theorem coefficientBaseChange_isPullback {A : Scheme.{u}} (a : A ⟶ S) :
    IsPullback (coefficientModelMap φ f a) (pullback.snd φ (a ≫ f)) (pullback.snd φ f) a := by
  unfold coefficientModelMap
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (.of_hasPullback φ f)
  rw [pullback.lift_fst]
  exact .of_hasPullback φ (a ≫ f)

end EtaleFundamentalGroups
