/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

/-! # Valuation overrings of a binary intersection -/

public section

namespace ValuationSubring

variable {K : Type*} [Field K]

/-- A valuation overring of the intersection of two valuation rings
contains at least one of the rings. The inverse of the sum of two
reciprocals supplies a witness if neither inclusion holds. -/
theorem le_or_le_of_inter (V W T : ValuationSubring K)
    (h : ∀ x : K, x ∈ V → x ∈ W → x ∈ T) : V ≤ T ∨ W ≤ T := by
  by_contra! hn
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hn.1
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp hn.2
  have hx₀ : x ≠ 0 := fun e ↦ hx' (e.symm ▸ T.zero_mem)
  have hy₀ : y ≠ 0 := fun e ↦ hy' (e.symm ▸ T.zero_mem)
  have hxW : x ∉ W := fun hm ↦ hx' (h _ hx hm)
  have hyV : y ∉ V := fun hm ↦ hy' (h _ hm hy)
  let z := x⁻¹ + y⁻¹
  have hv : z ∉ V.nonunits := by
    intro hz
    have ha := V.nonunits.sub_mem hz (V.inv_mem_nonunits_iff.mpr (Or.inr hyV))
    rw [show z - y⁻¹ = x⁻¹ from add_sub_cancel_right _ _, V.inv_mem_nonunits_iff] at ha
    exact ha.elim hx₀ (fun f ↦ f hx)
  have hw : z ∉ W.nonunits := by
    intro hz
    have ha := W.nonunits.sub_mem hz (W.inv_mem_nonunits_iff.mpr (Or.inr hxW))
    rw [show z - x⁻¹ = y⁻¹ from add_sub_cancel_left _ _, W.inv_mem_nonunits_iff] at ha
    exact ha.elim hy₀ (fun f ↦ f hy)
  have ht := h z⁻¹ (V.inv_mem_of_not_mem_nonunits hv) (W.inv_mem_of_not_mem_nonunits hw)
  have hz : z ∈ T.nonunits := T.nonunits.add_mem (T.inv_mem_nonunits_iff.mpr (Or.inr hx'))
    (T.inv_mem_nonunits_iff.mpr (Or.inr hy'))
  exact (T.mem_nonunits_iff_or.mp hz).elim (fun e ↦ hv (e.symm ▸ V.nonunits.zero_mem))
    (fun f ↦ f ht)

end ValuationSubring
