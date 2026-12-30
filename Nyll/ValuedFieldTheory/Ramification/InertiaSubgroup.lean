/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.RamificationGroup

/-! # Valuation inertia in the ambient field automorphism group -/

@[expose] public section

namespace ValuationSubring

variable {L : Type*} [Field L] (K : Type*) [Field K] [Algebra K L]

/-- The range of the inclusion from the residue-action kernel into the
ambient field automorphism group. -/
noncomputable def inertiaSubgroupIn (A : ValuationSubring L) : Subgroup (L ≃ₐ[K] L) :=
  ((A.decompositionSubgroup K).subtype.comp (A.inertiaSubgroup K).subtype).range

theorem mem_inertiaSubgroupIn_iff (A : ValuationSubring L) {σ : L ≃ₐ[K] L} :
    σ ∈ A.inertiaSubgroupIn K ↔
      ∃ d : A.decompositionSubgroup K, d ∈ A.inertiaSubgroup K ∧ (d : L ≃ₐ[K] L) = σ := by
  unfold inertiaSubgroupIn
  rw [MonoidHom.range_comp, Subgroup.range_subtype]
  exact Subgroup.mem_map

end ValuationSubring
