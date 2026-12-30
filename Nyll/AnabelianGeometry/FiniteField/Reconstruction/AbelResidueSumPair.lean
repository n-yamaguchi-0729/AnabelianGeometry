/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelResidueSum
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelResidueWeights

/-! # From the two-pole relation to arbitrary finite sets of simple poles -/

@[expose] public section

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K] {W : Divisor K F} {w : Place K F → K}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- A family of local weights for the residue identity at two distinct poles. -/
def ResidueWeights (W : Divisor K F) (w : Place K F → K) : Prop :=
  ∀ P Q : Place K F, P ≠ Q → ∀ f : LSpace (W + pt[P] + pt[Q]),
    evalAtPoint (W + pt[P] + pt[Q]) P f * w P +
      evalAtPoint (W + pt[P] + pt[Q]) Q f * w Q = 0

variable [Algebra.EssFiniteType K F]

/-- A normalized section with just two poles has zero weighted sum in
any larger pole set. -/
theorem ResidueWeights.exists_pair (hr : ResidueWeights W w) (hw : IsCanonicalClass W)
    {s : Finset (Place K F)} {P Q : Place K F} (hp : P ∈ s) (hq : Q ∈ s) (hne : P ≠ Q) :
    ∃ f : LSpace (W + simpleBound s), evalAtPoint _ P f = 1 ∧ residueSum w s _ f = 0 := by
  classical
  obtain ⟨b, hb, -⟩ := hw.exists_normalized_pair Q P
  have ht : ({Q, P} : Finset (Place K F)) ⊆ s :=
    Finset.insert_subset hq (Finset.singleton_subset_iff.mpr hp)
  have he : W + simpleBound {Q, P} = W + pt[Q] + pt[P] := by
    rw [simpleBound, Finset.sum_pair hne.symm, add_assoc]
  let g : LSpace (W + simpleBound {Q, P}) := ⟨b.val, by rw [he]; exact b.property⟩
  let f : LSpace (W + simpleBound s) :=
    ⟨g.val, lSpace_mono (add_le_add le_rfl (simpleBound_mono ht)) g.property⟩
  have hc (R : Place K F) :
      evalAtPoint _ R g = evalAtPoint _ R b :=
    evalAtPoint_eq_of_coeff (congrArg (fun D : Divisor K F => D R) he)
      g.property b.property rfl
  refine ⟨f, ?_, ?_⟩
  · rw [← hb, ← hc]
    refine evalAtPoint_eq_of_coeff ?_ f.property g.property rfl
    have hm : P ∈ ({Q, P} : Finset (Place K F)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self P)
    rw [add_apply, add_apply, simpleBound_one hp, simpleBound_one hm]
  · rw [residueSum_eq_of_subset w ht f g rfl, residueSum_apply, Finset.sum_pair hne.symm,
      hc, hc, mul_comm (w Q), mul_comm (w P)]
    exact hr Q P hne.symm b

/-- Subtract a normalized pair to eliminate one pole at a time. -/
theorem ResidueWeights.sum_zero (hr : ResidueWeights W w) (hw : IsCanonicalClass W)
    (s : Finset (Place K F)) (f : LSpace (W + simpleBound s)) :
    residueSum w s _ f = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [residueSum_apply, Finset.sum_empty]
  | insert P s hp ih =>
    have reduce (a : LSpace (W + simpleBound (insert P s))) (ha : evalAtPoint _ P a = 0) :
        residueSum w (insert P s) _ a = 0 := by
      have he : W + simpleBound (insert P s) - pt[P] = W + simpleBound s := by
        rw [simpleBound_insert hp, ← add_assoc, add_sub_cancel_right]
      rw [evalAtPoint_zero_iff, he] at ha
      rw [residueSum_eq_of_subset w (Finset.subset_insert P s) a ⟨a.val, ha⟩ rfl, ih]
    rcases s.eq_empty_or_nonempty with rfl | ⟨Q, hq⟩
    · apply reduce
      have he : W + simpleBound (insert P ∅) - pt[P] = W := by
        rw [simpleBound_insert hp, simpleBound_empty, zero_add, add_sub_cancel_right]
      have hl : LSpace (W + simpleBound (insert P ∅)) = LSpace W := by
        rw [simpleBound_insert hp, simpleBound_empty, zero_add, hw.lSpace_add_point_eq]
      rw [evalAtPoint_zero_iff, he, ← hl]
      exact f.property
    obtain ⟨b, hb, hz⟩ := hr.exists_pair hw (Finset.mem_insert_self P s)
      (Finset.mem_insert_of_mem hq) (fun e => hp (e.symm ▸ hq))
    have h := reduce (f - evalAtPoint _ P f • b) (by
      rw [map_sub, map_smul, hb, smul_eq_mul, mul_one, sub_self])
    rwa [map_sub, map_smul, hz, smul_zero, sub_zero] at h

end AlgebraicCurve.Divisor
