/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Order.Atoms
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

/-!
# Approximation for maximal proper valuation rings

A nonunit in a maximal proper valuation ring has powers arbitrarily small.
Distinct such valuation rings admit an element small at the first whose
inverse is small at the second.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

variable {A : Type*} [Field A] {U V : ValuationSubring A} {x : A}

/-- Inverting a nonzero nonunit of a maximal proper valuation ring gives the field. -/
theorem exists_pow_mem (h : IsCoatom U) (hx : x ∈ U.nonunits) (hn : x ≠ 0)
    (z : A) : ∃ n : ℕ, z * x ^ n ∈ U := by
  have hx' := U.nonunits_subset hx
  let S : Subring A := {
    carrier := {z | ∃ n : ℕ, z * x ^ n ∈ U}
    zero_mem' := ⟨0, by rw [zero_mul]; exact U.zero_mem⟩
    one_mem' := ⟨0, by simp only [pow_zero, mul_one, one_mem]⟩
    add_mem' := by
      rintro a b ⟨i, hi⟩ ⟨j, hj⟩
      refine ⟨i + j, ?_⟩
      rw [add_mul, pow_add, ← mul_assoc, mul_comm (x ^ i), ← mul_assoc]
      exact U.add_mem _ _ (U.mul_mem _ _ hi (pow_mem hx' _)) (U.mul_mem _ _ hj (pow_mem hx' _))
    neg_mem' := by
      rintro a ⟨i, hi⟩
      exact ⟨i, by rw [neg_mul]; exact U.neg_mem _ hi⟩
    mul_mem' := by
      rintro a b ⟨i, hi⟩ ⟨j, hj⟩
      exact ⟨i + j, by rw [pow_add, mul_mul_mul_comm]; exact U.mul_mem _ _ hi hj⟩ }
  have hu : U.toSubring ≤ S := fun x hx ↦ ⟨0, by rwa [pow_zero, mul_one]⟩
  let W := ValuationSubring.ofLE U S hu
  have hlt : U < W := by
    apply lt_of_le_not_ge hu
    intro he
    have hi : x⁻¹ ∈ W := ⟨1, by rw [pow_one, inv_mul_cancel₀ hn]; exact U.one_mem⟩
    exact ((U.mem_nonunits_iff_or.mp hx).resolve_left hn) (he hi)
  have ht : z ∈ W := by rw [h.2 W hlt]; exact ValuationSubring.mem_top _
  exact ht

/-- One may simultaneously separate two distinct maximal proper valuation rings. -/
theorem exists_small (hu : IsCoatom U) (hv : IsCoatom V) (he : U ≠ V) :
    ∃ x : A, x ≠ 0 ∧ x ∈ U.nonunits ∧ x⁻¹ ∈ V.nonunits := by
  have hn : ¬U ≤ V := fun h ↦ hv.1 (hu.2 V (h.lt_of_ne he))
  have hm : ¬V ≤ U := fun h ↦ hu.1 (hv.2 U (h.lt_of_ne he.symm))
  obtain ⟨a, ha, ha'⟩ := not_le_iff_exists_mem_notMem.mp hn
  obtain ⟨b, hb, hb'⟩ := not_le_iff_exists_mem_notMem.mp hm
  have ha₀ : a ≠ 0 := fun h ↦ ha' (h ▸ V.zero_mem)
  have hb₀ : b ≠ 0 := fun h ↦ hb' (h ▸ U.zero_mem)
  refine ⟨b⁻¹ * a, mul_ne_zero (inv_ne_zero hb₀) ha₀, ?_, ?_⟩
  · exact U.mul_mem_nonunits (U.inv_mem_nonunits_iff.mpr (Or.inr hb')) ha
  · rw [mul_inv_rev, inv_inv]
    exact V.mul_mem_nonunits (V.inv_mem_nonunits_iff.mpr (Or.inr ha')) hb

open Filter

/-- A nonzero nonunit has arbitrarily small powers. -/
theorem eventually_mul_pow (h : IsCoatom U) (hx : x ∈ U.nonunits) (hn : x ≠ 0)
    (z : A) : ∀ᶠ n : ℕ in atTop, z * x ^ n ∈ U.nonunits := by
  obtain ⟨i, hi⟩ := exists_pow_mem h hx hn z
  filter_upwards [eventually_ge_atTop (i + 1)] with n hn'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn'
  rw [pow_add, pow_succ, ← mul_assoc, ← mul_assoc, mul_comm _ x]
  exact U.mul_mem_nonunits (U.mul_mem_nonunits hx hi) (pow_mem (U.nonunits_subset hx) _)

end Nyll.NeukirchUchida.Rigid
