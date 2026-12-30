/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Comparing residue values on an intersection of valuation rings -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {A B : Type*} [Field A] [Field B]

/-- A nonvanishing reduction gives the regularity of the inverse
and identifies its reduction. -/
theorem residue_inverse (W : ValuationSubring B) {b : B} (hb : b ∈ W)
    (hn : residue W ⟨b, hb⟩ ≠ 0) :
    ∃ hi : b⁻¹ ∈ W, residue W ⟨b⁻¹, hi⟩ = (residue W ⟨b, hb⟩)⁻¹ := by
  have h : b ∉ W.nonunits :=
    fun h ↦ hn ((residue_eq_zero_iff _).mpr (W.coe_mem_nonunits_iff.mp h))
  rw [W.mem_nonunits_iff_or, not_or, not_not] at h
  have he : (⟨b, hb⟩ : W) * ⟨b⁻¹, h.2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h.1)
  refine ⟨h.2, (inv_eq_of_mul_eq_one_right ?_).symm⟩
  rw [← map_mul, he, map_one]

/-- To test integrality at one place it suffices to compare
reductions on the intersection with any auxiliary valuation ring.
A unit or its inverse belongs to that ring, and every nonunit can
be translated into a unit by adding one. -/
theorem integral_of_intersection (U : ValuationSubring A) (W V : ValuationSubring B)
    (i : B →+* A) (r : ResidueField W →+* ResidueField U)
    (h : ∀ b : B, b ∈ V → ∀ hb : b ∈ W, ∃ ha : i b ∈ U,
      r (residue W ⟨b, hb⟩) = residue U ⟨i b, ha⟩) :
    W ≤ U.comap i := by
  have unit (x : B) (hx : x ∈ W) (hn : residue W ⟨x, hx⟩ ≠ 0) : i x ∈ U := by
    rcases V.mem_or_inv_mem x with hv | hv
    · exact (h x hv hx).choose
    obtain ⟨hi, he⟩ := residue_inverse W hx hn
    obtain ⟨ha, hr⟩ := h (x⁻¹) hv hi
    have hne : residue U ⟨i (x⁻¹), ha⟩ ≠ 0 := by
      rw [← hr, he]
      exact (map_ne_zero_iff r r.injective).mpr (inv_ne_zero hn)
    have hh := (residue_inverse U ha hne).choose
    rwa [map_inv₀, inv_inv] at hh
  intro b hb
  change i b ∈ U
  by_cases hn : residue W ⟨b, hb⟩ = 0
  · have h' : residue W ((⟨b, hb⟩ : W) + 1) ≠ 0 := by
      rw [map_add, hn, zero_add, map_one]
      exact one_ne_zero
    have hv := U.sub_mem (unit (b + 1) (W.add_mem _ _ hb W.one_mem) h') U.one_mem
    rwa [map_add, map_one, add_sub_cancel_right] at hv
  exact unit b hb hn

end Nyll.NeukirchUchida.Positive
