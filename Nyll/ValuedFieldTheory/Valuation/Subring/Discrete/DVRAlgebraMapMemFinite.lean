/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Nyll.SchemeTheory.RingTheory.Dimension.SubalgebraNoetherianDimensionLEOne

import StacksFrontier.RingTheory.Valuation.Criteria

/-! # Valuation rings containing a one-dimensional Noetherian domain -/

@[expose] public section

theorem ValuationSubring.isDiscreteValuationRing_of_algebraMap_mem_of_finite
    {A K L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Module.Finite K L]
    (O : ValuationSubring L) (hA : ∀ a : A, algebraMap A L a ∈ O) (hO : O ≠ ⊤) :
    IsDiscreteValuationRing O := by
  have hnoeth : IsNoetherianRing O :=
    (Subalgebra.isNoetherianRing_and_dimensionLEOne_of_isFractionRing_of_finite (K := K)
      (⟨O.toSubring.toSubsemiring, hA⟩ : Subalgebra A L)).1
  refine ((valuation_ring_noetherian_iff_dvr_or_field O).mp hnoeth).resolve_right ?_
  intro hField
  apply hO
  ext x
  refine ⟨fun _ ↦ ValuationSubring.mem_top x, fun _ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (IsFractionRing.surjective_iff_isField (R := O) (K := L)).mpr hField x
  exact y.property
