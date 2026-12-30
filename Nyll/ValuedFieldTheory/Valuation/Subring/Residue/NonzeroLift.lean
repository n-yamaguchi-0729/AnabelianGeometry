/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Arithmetic.MemSubMemNonunits
public import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

/-! # Nonzero simultaneous representatives of residue classes -/

public section

open IsLocalRing

namespace ValuationSubring

variable {K ι : Type*} [Field K] [Finite ι]
    (V : ι → ValuationSubring K) (hv : ∀ i, V i ≠ ⊤)

include hv

private theorem nonzero_small_at (i : ι) :
    ∃ x : K, x ≠ 0 ∧ x ∈ (V i).nonunits ∧ ∀ j, x ∈ V j := by
  obtain ⟨a, _, ha⟩ := Set.not_subset.mp (lt_top_iff_ne_top.mpr (hv i)).not_ge
  have ha0 : a ≠ 0 := fun e ↦ ha (e.symm ▸ (V i).zero_mem)
  have hi := (V i).inv_mem_nonunits_iff.mpr (Or.inr ha)
  obtain ⟨t, ht, hta, hunit⟩ := exists_mul_mem_forall V a⁻¹
  have ht0 : t ≠ 0 := by
    intro h
    have e := hunit i ((V i).nonunits_le hi)
    rw [h, map_zero] at e
    exact zero_ne_one e
  refine ⟨a⁻¹ * t, mul_ne_zero (inv_ne_zero ha0) ht0, (V i).mul_mem_nonunits hi (ht i), ?_⟩
  rw [mul_comm]
  exact hta

/-- The maximal ideals of finitely many proper valuation rings of a field
contain a common nonzero element. No independence assumption is needed. -/
theorem exists_nonzero_mem_nonunits :
    ∃ x : K, x ≠ 0 ∧ ∀ i, x ∈ (V i).nonunits := by
  classical
  let := Fintype.ofFinite ι
  choose a ha hi hall using nonzero_small_at V hv
  refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha i, fun i ↦ ?_⟩
  rw [← Finset.mul_prod_erase _ a (Finset.mem_univ i)]
  exact (V i).mul_mem_nonunits (hi i) (prod_mem fun j _ ↦ hall j i)

/-- A simultaneous lift can be chosen nonzero even when all the given
residues vanish. In particular it can serve as a denominator. -/
theorem exists_nonzero_forall_residue_eq (h : ∀ i j, V i ≤ V j → i = j)
    (r : ∀ i, ResidueField (V i)) :
    ∃ (x : K) (_ : x ≠ 0) (hx : ∀ i, x ∈ V i), ∀ i, residue (V i) ⟨x, hx i⟩ = r i := by
  obtain ⟨x, hx, he⟩ := exists_forall_residue_eq V h r
  by_cases h0 : x = 0
  · subst x
    obtain ⟨t, ht, hm⟩ := exists_nonzero_mem_nonunits V hv
    refine ⟨t, ht, fun i ↦ (V i).nonunits_le (hm i), fun i ↦ ?_⟩
    rw [← he]
    change residue (V i) _ = residue (V i) 0
    rw [map_zero]
    exact (residue_eq_zero_iff _).mpr ((V i).coe_mem_nonunits_iff.mp (hm i))
  exact ⟨x, h0, hx, he⟩

end ValuationSubring
