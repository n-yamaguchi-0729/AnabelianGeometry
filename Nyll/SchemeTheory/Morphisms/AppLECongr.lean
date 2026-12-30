/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import StacksFrontier.AlgebraicGeometry.Pushout.FlatSectionsDescent

/-!
# Restricted sections on the top open

The restricted section map on the top opens agrees with the global section map.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

/-- Every source open lies in the inverse image of the whole target. -/
theorem opens_le_preimage_top {X Y : Scheme.{u}} (f : X ⟶ Y) (U : X.Opens) :
    U ≤ f ⁻¹ᵁ ⊤ :=
  (le_top : U ≤ ⊤).trans f.preimage_top.ge

/-- Restricting a scheme morphism from the top open to the top open gives its
usual map on global sections. -/
theorem appLE_top_eq_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) :
    f.appLE ⊤ ⊤ (opens_le_preimage_top f ⊤) = f.appTop :=
  f.appLE_eq_app

end AlgebraicGeometry.Scheme.Hom
