module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaAssembly

/-! # Actual intermediate boundary counts from the top deck action -/

public section

namespace ProCGroups.ProC.FiniteBoundaryPlaceChart

/-- Equality of all fixed-point counts on the two top cover boundaries
gives equality of their actual intermediate boundary counts. -/
theorem card_intermediateBoundary_eq_of_card_fixedBy_eq
    {G : Type*} [Group G] [Finite G] (X Y : FiniteBoundaryPlaceChart G)
    (hfixed :
      let _ : MulAction G X.UpperBoundary := X.action
      let _ : MulAction G Y.UpperBoundary := Y.action
      ∀ g : G, Nat.card (MulAction.fixedBy X.UpperBoundary g) =
        Nat.card (MulAction.fixedBy Y.UpperBoundary g))
    (H : Subgroup G) :
    Nat.card (X.IntermediateBoundary H) = Nat.card (Y.IntermediateBoundary H) := by
  let : Finite X.UpperBoundary := X.finiteBoundary
  let : Finite Y.UpperBoundary := Y.finiteBoundary
  let : MulAction G X.UpperBoundary := X.action
  let : MulAction G Y.UpperBoundary := Y.action
  exact (X.card_subgroup_orbits H).symm.trans
    ((MulAction.card_subgroup_orbits_eq_of_card_fixedBy_eq hfixed H).trans
      (Y.card_subgroup_orbits H))

end ProCGroups.ProC.FiniteBoundaryPlaceChart
