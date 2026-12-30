/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Ramification index as the order of a uniformizer

The length definition computes the ramification index in the prime localization.
The radical divisibility argument in Tag 0BUB is applied in
`FiniteIdealRadicalTameDivisibility`.

Reference: https://stacks.math.columbia.edu/tag/0BUB
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Inertia

universe u v

/-- An original DVR uniformizer computes the actual ramification index
through the literal composite coefficient map into the prime localization.
The A-action on that localization stays inside the existing length owner. -/
theorem ramificationIdx_eq_ord_localized_uniformizer
    {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsDomain A] [IsDiscreteValuationRing A] [Algebra A B]
    (Q : Ideal B) [Q.IsPrime] [Q.LiesOver (IsLocalRing.maximalIdeal A)]
    (π : A) (hπ : Irreducible π) :
    Q.ramificationIdx A =
      (Ring.ord (Localization.AtPrime Q)
        (algebraMap B (Localization.AtPrime Q) (algebraMap A B π))).toNat := by
  have hunder : Q.under A = Ideal.span (Set.singleton π) :=
    (Q.over_def (IsLocalRing.maximalIdeal A)).symm.trans
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ)
  rw [Ideal.ramificationIdx_def, hunder, Ideal.map_span]
  erw [Set.image_singleton]
  rfl

end EtaleFundamentalGroups.Inertia

end
