/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Subgroup.Map

/-! # Comparing absolute and retained inertia by their quotient maps -/

public section

namespace AnabelianGeometry.CuspidalInertia

/-- The image of a retained cusp in the arithmetic group is computed by
the original absolute group map once the two quotient maps commute. -/
theorem cuspAbsoluteImage_of_factorizations
    {A G K E : Type*} [Group A] [Group G] [Group K] [Group E]
    (u : A →* G) (v : G →* K) (i : K →* E) (w : G →* E)
    (J : Subgroup A) (I : Subgroup G) (L : Subgroup K)
    (hI : I = J.map u) (hL : L = I.map v) (hw : i.comp v = w) :
    L.map i = J.map (w.comp u) := by
  calc
    L.map i = (I.map v).map i := congrArg (Subgroup.map i) hL
    _ = I.map (i.comp v) := Subgroup.map_map I i v
    _ = I.map w := congrArg I.map hw
    _ = (J.map u).map w := congrArg (Subgroup.map w) hI
    _ = J.map (w.comp u) := Subgroup.map_map J w u

end AnabelianGeometry.CuspidalInertia
