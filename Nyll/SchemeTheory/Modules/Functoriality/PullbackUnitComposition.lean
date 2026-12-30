/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.PullbackSections

/-! # Evaluating the Stacks composite unit on an open -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem unit_app_comp_pullbackComp_inv
    {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) (M : X.Modules) (U : X.Opens) :
    ((pullbackPushforwardAdjunction (g ≫ f)).unit.app M).app U ≫
        ((pullbackComp g f).inv.app M).app ((g ≫ f) ⁻¹ᵁ U) =
      ((pullbackPushforwardAdjunction f).unit.app M).app U ≫
        ((pullbackPushforwardAdjunction g).unit.app
          ((pullback f).obj M)).app (f ⁻¹ᵁ U) := by
  have h := congrArg (fun k => Hom.app k U) (pullbackComp_unit g f M)
  simp only [Hom.comp_app, pushforward_map_app, pushforwardComp_hom_app_app] at h
  exact h

end AlgebraicGeometry.Scheme.Modules
