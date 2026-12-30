/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSinglePoleMatch

/-! # Orthogonality to canonical sections solves the simple-pole interpolation problem -/

public section

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F] [IsAlgClosed K]
  [Algebra.EssFiniteType K F] {W : Divisor K F} {w : Place K F → K}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- Subtract a section matching the coefficient at one pole, then solve
the remaining interpolation problem with that pole removed. -/
theorem ResidueWeights.exists_evaluation (hr : ResidueWeights W w)
    (hw : IsCanonicalClass W) (hn : ∀ P, w P ≠ 0) (s : Finset (Place K F)) (u : Place K F → K)
    (hu : ∀ α : LSpace W, (∑ R ∈ s, w R * u R * evalAtPoint W R α) = 0) :
    ∃ f : LSpace (simpleBound s), ∀ P ∈ s, evalAtPoint (simpleBound s) P f = u P := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | insert P s hp ih =>
    obtain ⟨b, hb⟩ := exists_single_pole_match hw hn hp u hu
    let v := fun R => u R - evalAtPoint (simpleBound (insert P s)) R b
    have hv (α : LSpace W) : (∑ R ∈ s, w R * v R * evalAtPoint W R α) = 0 := by
      have h : (∑ R ∈ insert P s, w R * v R * evalAtPoint W R α) = 0 := by
        unfold v
        simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, hu α,
          hr.evaluation_zero hw (insert P s) b α, sub_zero]
      have hz : v P = 0 := sub_eq_zero.mpr hb.symm
      rwa [Finset.sum_insert hp, hz, mul_zero, zero_mul, zero_add] at h
    obtain ⟨g, hg⟩ := ih v hv
    let f : LSpace (simpleBound (insert P s)) :=
      ⟨g.val, lSpace_mono (simpleBound_mono (Finset.subset_insert P s)) g.property⟩
    have hz : evalAtPoint _ P f = 0 := by
      have he : simpleBound (insert P s) - pt[P] = simpleBound s := by
        rw [simpleBound_insert hp, add_sub_cancel_right]
      rw [evalAtPoint_zero_iff, he]
      exact g.property
    refine ⟨f + b, fun Q hQ => ?_⟩
    rw [map_add]
    rcases Finset.mem_insert.mp hQ with rfl | hq
    · rw [hz, zero_add, hb]
    · rw [evalAtPoint_insert hp hq f g rfl, hg Q hq]
      exact sub_add_cancel _ _

/-- The weighted evaluation relation is both necessary and sufficient. -/
theorem ResidueWeights.evaluation_iff (hr : ResidueWeights W w)
    (hw : IsCanonicalClass W) (hn : ∀ P, w P ≠ 0) (s : Finset (Place K F)) (u : Place K F → K) :
    (∃ f : LSpace (simpleBound s), ∀ P ∈ s, evalAtPoint (simpleBound s) P f = u P) ↔
      ∀ α : LSpace W, (∑ R ∈ s, w R * u R * evalAtPoint W R α) = 0 := by
  refine ⟨?_, hr.exists_evaluation hw hn s u⟩
  rintro ⟨f, hf⟩ α
  refine Eq.trans (Finset.sum_congr rfl fun R hR => ?_) (hr.evaluation_zero hw s f α)
  rw [hf R hR]

end AlgebraicCurve.Divisor
