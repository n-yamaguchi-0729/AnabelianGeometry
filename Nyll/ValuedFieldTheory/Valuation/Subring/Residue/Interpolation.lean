/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.NonzeroLift

/-! # Weak approximation with prescribed poles and residues -/

public section

open IsLocalRing

namespace ValuationSubring

variable {K ι : Type*} [Field K] [Finite ι] (V : ι → ValuationSubring K)

/-- For pairwise incomparable proper valuation rings, prescribe a residue
on any subset and a pole at every remaining place. The construction also
works when only poles are prescribed. -/
theorem exists_forall_poles_and_residues (hv : ∀ i, V i ≠ ⊤)
    (h : ∀ i j, V i ≤ V j → i = j)
    (regular : ι → Prop) (r : ∀ i, regular i → ResidueField (V i)) :
    ∃ x : K, ∀ i, (x ∈ V i ↔ regular i) ∧
      ∀ (hx : x ∈ V i) (hi : regular i), residue (V i) ⟨x, hx⟩ = r i hi := by
  classical
  let n := fun i ↦ if hi : regular i then r i hi else 1
  let d := fun i ↦ if regular i then (1 : ResidueField (V i)) else 0
  obtain ⟨a, ha, hn⟩ := exists_forall_residue_eq V h n
  obtain ⟨b, hb, hvb, hd⟩ := exists_nonzero_forall_residue_eq V hv h d
  refine ⟨a / b, fun i ↦ ?_⟩
  have key (hx : a / b ∈ V i) : residue (V i) ⟨a / b, hx⟩ * d i = n i := by
    rw [← hd, ← hn, ← map_mul]
    exact congrArg (residue (V i)) (Subtype.ext (div_mul_cancel₀ a hb))
  by_cases hr : regular i
  · have hu : b ∉ (V i).nonunits := by
      intro h₀
      have e : residue (V i) ⟨b, hvb i⟩ = 0 :=
        (residue_eq_zero_iff _).mpr ((V i).coe_mem_nonunits_iff.mp h₀)
      rw [hd i, show d i = 1 from ite_eq_left hr] at e
      exact one_ne_zero e
    have hx : a / b ∈ V i := by
      rw [div_eq_mul_inv]
      exact (V i).mul_mem _ _ (ha i) ((V i).inv_mem_of_not_mem_nonunits hu)
    refine ⟨iff_of_true hx hr, fun _ hi ↦ ?_⟩
    simpa only [d, ite_eq_left hi, mul_one, n, dite_eq_left hi] using key hx
  · have hnmem : a / b ∉ V i := by
      intro hx
      have he := key hx
      rw [show d i = 0 from ite_eq_right hr, mul_zero, show n i = 1 from dite_eq_right hr] at he
      exact zero_ne_one he
    exact ⟨iff_of_false hnmem hr, fun _ hi ↦ (hr hi).elim⟩

end ValuationSubring
