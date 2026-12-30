/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

import StacksFrontier.RingTheory.DiscreteValuationRing.Existence

/-! # A discrete valuation ring dominating a Noetherian local domain -/

@[expose] public section

open IsLocalRing

universe u v

theorem IsLocalRing.exists_valuationSubring_isDiscreteValuationRing_dominates
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] (hR : ¬ IsField R)
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing ↥V ∧
      (∀ r : R, algebraMap R K r ∈ V) ∧
      (∀ r : R, r ∈ maximalIdeal R ↔ algebraMap R K r ∈ V.nonunits) := by
  obtain ⟨A, hDVR, hfrac, hlocal⟩ :=
    exists_isDiscreteValuationRing_isFractionRing_of_not_isField K (L := K) hR
  let : IsDiscreteValuationRing A := hDVR
  let : IsFractionRing A K := hfrac
  let : IsLocalHom (algebraMap R A) := hlocal
  have hval (x : K) : x ∈ A.toSubring ∨ x⁻¹ ∈ A.toSubring := by
    rcases ValuationRing.isInteger_or_isInteger (↥A) x with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl (ha ▸ a.property)
    · exact Or.inr (ha ▸ a.property)
  let V := ValuationSubring.ofSubring A.toSubring hval
  refine ⟨V, hDVR, A.algebraMap_mem, fun r ↦ ?_⟩
  let a : V := algebraMap R A r
  have ha : r ∈ maximalIdeal R ↔ a ∈ maximalIdeal V := by
    change r ∈ maximalIdeal R ↔ r ∈ (maximalIdeal A).comap (algebraMap R A)
    rw [IsLocalRing.maximalIdeal_comap]
  exact ha.trans (ValuationSubring.coe_mem_nonunits_iff (a := a)).symm
