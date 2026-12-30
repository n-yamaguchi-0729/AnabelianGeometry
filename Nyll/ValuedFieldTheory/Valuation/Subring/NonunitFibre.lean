/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

/-! # Arithmetic of fibres of the residue map -/

public section

namespace ValuationSubring

variable {A : Type*} [Field A] (U : ValuationSubring A) {a b x y : A}

/-- A function reducing to an element of the valuation ring
belongs to that ring. -/
theorem mem_of_sub_mem_nonunits (hx : x - a ∈ U.nonunits) (ha : a ∈ U) : x ∈ U := by
  have h := U.add_mem _ _ (U.nonunits_subset hx) ha
  rwa [sub_add_cancel] at h

/-- Add functions and their residue representatives. -/
theorem add_sub_add_mem_nonunits (hx : x - a ∈ U.nonunits) (hy : y - b ∈ U.nonunits) :
    x + y - (a + b) ∈ U.nonunits := by
  rw [add_sub_add_comm]
  exact U.nonunits.add_mem hx hy

/-- Negate a function and its residue representative. -/
theorem neg_sub_neg_mem_nonunits (hx : x - a ∈ U.nonunits) : -x - -a ∈ U.nonunits := by
  rw [neg_sub_neg, ← neg_sub]
  exact U.nonunits.neg_mem hx

/-- Multiply functions with integral residue representatives. -/
theorem mul_sub_mul_mem_nonunits (hx : x - a ∈ U.nonunits) (hy : y - b ∈ U.nonunits)
    (ha : a ∈ U) (hb : b ∈ U) : x * y - a * b ∈ U.nonunits := by
  have h := U.nonunits.add_mem (U.mul_mem_nonunits hx (U.mem_of_sub_mem_nonunits hy hb))
    (U.mul_mem_nonunits hy ha)
  rwa [sub_mul, sub_mul, mul_comm y a, mul_comm b a, sub_add_sub_cancel] at h

variable {k : Type*} [Field k]

/-- A coefficient which reduces to zero is zero. -/
theorem eq_zero_of_map_mem_nonunits (i : k →+* A) (hi : ∀ t : k, i t ∈ U)
    {b : k} (h : i b ∈ U.nonunits) : b = 0 := by
  rcases U.mem_nonunits_iff_or.mp h with e | e
  · exact (map_eq_zero _).mp e
  exact (e (by rw [← map_inv₀]; exact hi _)).elim

end ValuationSubring
