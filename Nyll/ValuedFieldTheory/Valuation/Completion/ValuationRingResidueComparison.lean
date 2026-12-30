/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Completion.DiscreteValuedCompletion
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ResidueField

/-! # The residue field of the actual valued completion -/

@[expose] public section

noncomputable section

open Filter Topology

namespace ValuationTheory.DiscreteValuationField.Valuation

universe u v

variable {K : Type u} [Field K] {Γ : Type v} [LinearOrderedCommGroupWithZero Γ]

/-- The original valuation ring surjects onto the residue field of its
actual valued completion. -/
theorem completion_residueMap_surjective (ν : _root_.Valuation K Γ) :
    let w : _root_.Valuation ν.Completion Γ := Valued.v
    let _ : ν.HasExtension w := completion_hasExtension ν
    Function.Surjective
      (IsLocalRing.ResidueField.map (algebraMap ν.valuationSubring w.valuationSubring)) := by
  intro w hw
  let V := ν.valuationSubring
  let I : K →+* ν.Completion := algebraMap K ν.Completion
  intro q
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective q
  let c : ν.Completion := y
  have hopen : IsOpen {z : ν.Completion | w.restrict (z - c) < 1} := by
    exact (Valued.isOpen_ball ν.Completion 1).preimage (continuous_id.sub continuous_const)
  have hmem : c ∈ {z : ν.Completion | w.restrict (z - c) < 1} := by
    change w.restrict (c - c) < 1
    rw [sub_self, map_zero]
    exact zero_lt_one
  obtain ⟨z, hz⟩ :=
    UniformSpace.Completion.denseRange_coe.mem_nhds (hopen.mem_nhds hmem)
  let x : K := WithVal.equiv ν z
  have hclose : w (I x - c) < 1 := w.restrict_lt_one_iff.mp hz
  have hx : ν x ≤ 1 := by
    rw [← completion_valuation_algebraMap ν x]
    change w (I x) ≤ 1
    have h := w.map_add (I x - c) c
    rw [sub_add_cancel] at h
    exact h.trans (max_le hclose.le y.property)
  let a : V := ⟨x, hx⟩
  refine ⟨IsLocalRing.residue V a, ?_⟩
  rw [IsLocalRing.ResidueField.map_residue]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr (w.mem_maximalIdeal_iff.mpr hclose)

/-- The residue fields of a valuation and its completion are identified
by the actual inclusion of the valuation rings. -/
noncomputable def completionResidueFieldEquiv (ν : _root_.Valuation K Γ) :
    IsLocalRing.ResidueField ν.valuationSubring ≃+*
      IsLocalRing.ResidueField
        (Valued.v : _root_.Valuation ν.Completion Γ).valuationSubring := by
  let w : _root_.Valuation ν.Completion Γ := Valued.v
  let : ν.HasExtension w := completion_hasExtension ν
  exact ValuationTheory.DiscreteValuationField.ResidueField.ringEquivOfSurjective
    (algebraMap ν.valuationSubring w.valuationSubring) (completion_residueMap_surjective ν)

end ValuationTheory.DiscreteValuationField.Valuation
