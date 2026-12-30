/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.DVRAlgebraMapMemFinite
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ChevalleyExtension

import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.CenterOverDVR

/-! # Lifts places using domination of the base DVR and the Noetherian valuation criterion -/

@[expose] public section

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Place.exists_restrict_eq {K F' M : Type*} [Field K] [Field F']
  [Field M]
    [Algebra K F'] [Algebra K M] [Algebra F' M] [IsScalarTower K F' M]
    [FiniteDimensional F' M] (w : Place K F') :
    ∃ W : Place K M, W.restrict F' = w := by
  obtain ⟨B, _, _, same⟩ :=
    ValuationTheory.DiscreteValuationField.Valuation.exists_extension_valuationSubring
      (L := M) w.toValuationSubring.valuation
  have eq : B.comap (algebraMap F' M) = w.toValuationSubring := by
    apply ValuationSubring.ext
    intro x
    simpa only [ValuationSubring.mem_comap, ValuationSubring.valuationSubring_valuation,
      ValuationSubring.mem_toSubring] using same x
  have over := (ValuationSubring.DVR.over_iff_comap_eq w.toValuationSubring B).mpr eq
  have proper := ValuationSubring.DVR.ne_top_of_over F' B over
  have : IsDiscreteValuationRing B :=
    ValuationSubring.isDiscreteValuationRing_of_algebraMap_mem_of_finite
      (K := F') B over.mem proper
  have constants (c : K) : algebraMap K M c ∈ B := by
    rw [IsScalarTower.algebraMap_apply K F' M]
    exact over.mem ⟨_, w.algebraMap_mem' c⟩
  exact ⟨⟨B, constants, proper, inferInstance⟩, Place.ext eq⟩
