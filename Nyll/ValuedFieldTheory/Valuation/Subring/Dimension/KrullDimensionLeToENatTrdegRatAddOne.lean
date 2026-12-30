/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Nyll.ValuedFieldTheory.Valuation.Subring.Dimension.KrullDimensionLeKrullDimensionComapAddTrdeg
import Nyll.SchemeTheory.RingTheory.Dimension.SubalgebraNoetherianDimensionLEOne

/-! # The rational base term in the dimension bound for valuation rings -/

@[expose] public section

namespace ValuationSubring

/-- Krull–Akizuki applied to the intermediate ring between the integers and
the rationals gives the full base contribution, including the trivial valuation. -/
private theorem rational_dimension_bound (B : ValuationSubring ℚ) : ringKrullDim B ≤ 1 := by
  let S : Subalgebra ℤ ℚ :=
    ⟨B.toSubring.toSubsemiring, fun z ↦ intCast_mem B z⟩
  have : Ring.DimensionLEOne B :=
    (Subalgebra.isNoetherianRing_and_dimensionLEOne_of_isFractionRing_of_finite
      (K := ℚ) S).2.1
  exact Ring.krullDimLE_iff.mp (inferInstanceAs (Ring.KrullDimLE 1 B))

theorem ringKrullDim_le_toENat_trdeg_rat_add_one
    {L : Type*} [Field L] [Algebra ℚ L] (A : ValuationSubring L) :
    ringKrullDim A ≤ (Cardinal.toENat (Algebra.trdeg ℚ L) : WithBot ℕ∞) + 1 := by
  refine (A.ringKrullDim_le_ringKrullDim_comap_add_trdeg (K := ℚ)).trans ?_
  rw [add_comm _ (1 : WithBot ℕ∞)]
  exact add_le_add (rational_dimension_bound _) le_rfl

end ValuationSubring
