/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Hilbert90
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.ZMod

/-!
# Quadratic characters as signs of radicals

A continuous quadratic character of an open subgroup factors through the
restrictions to a finite field extension. Apply Hilbert 90 to its sign.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField KummerMap
open scoped Topology

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    (U : OpenSubgroup Gal(A/K)) (χ : U → ZMod 2)

private theorem finite_character (hc : Continuous χ)
    (ha : ∀ g h, χ (g * h) = χ g + χ h) :
    ∃ E : IntermediateField K A, FiniteDimensional K E ∧
      ∀ g t : U, (∀ x : E, g.val x = t.val x) → χ g = χ t := by
  have h₁ : χ 1 = 0 := by simpa using ha 1 1
  let S := (Subtype.val : U → Gal(A/K)) '' (χ ⁻¹' {0})
  have hopen : IsOpen S := U.isOpen.isOpenMap_subtypeVal _
    ((isOpen_discrete ({0} : Set (ZMod 2))).preimage hc)
  have hone : (1 : Gal(A/K)) ∈ S := ⟨1, h₁, rfl⟩
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff K A S).mp
    (hopen.mem_nhds hone)
  refine ⟨E, hE, fun g t ht ↦ ?_⟩
  have hfix : g.val⁻¹ * t.val ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx ↦ g.val.symm_apply_eq.mpr (ht ⟨x, hx⟩).symm
  obtain ⟨h, hh, he⟩ := hsub hfix
  have he' : g * h = t := Subtype.ext (show g.val * h.val = t.val by rw [he, mul_inv_cancel_left])
  have hz : χ h = 0 := hh
  simpa only [he', hz, add_zero] using (ha g h).symm

private def signValue (A : Type*) [Field A] (z : ZMod 2) : A := if z = 0 then 1 else -1

private theorem signValue_add (g : Gal(A/K)) (x y : ZMod 2) :
    signValue A (x + y) = signValue A x * g (signValue A y) := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
    simp only [signValue, add_zero, ↓reduceIte, map_one, mul_one, zero_add, one_ne_zero,
      map_neg, mul_neg, show (1 : ZMod 2) + 1 = 0 by decide, neg_neg]

/-- A continuous additive character modulo two is the sign of the action
on a single nonzero element with fixed square. -/
theorem character_radical [CharZero A] (hc : Continuous χ)
    (ha : ∀ g h, χ (g * h) = χ g + χ h) :
    ∃ y : A, y ≠ 0 ∧ (∀ g : U, g.val (y ^ 2) = y ^ 2) ∧
      ∀ g : U, χ g = 0 ↔ g.val y = y := by
  obtain ⟨E, _, he⟩ := finite_character U χ hc ha
  obtain ⟨y, hy, h⟩ := finite_hilbert90 E (fun g : U ↦ signValue A (χ g))
    (fun g ↦ by unfold signValue; split <;> simp only [ne_eq, one_ne_zero, not_false_eq_true,
      neg_eq_zero])
    (fun g t ↦ by rw [ha, signValue_add g.val]) (fun g t ht ↦ congrArg _ (he g t ht))
  refine ⟨y, hy, fun g ↦ ?_, fun g ↦ ?_⟩
  · rw [map_pow, h]
    unfold signValue
    split <;> simp only [one_mul, neg_mul, even_two, Even.neg_pow]
  rw [h]
  unfold signValue
  split
  next hz => exact iff_of_true hz (one_mul _)
  next hn =>
    rw [neg_one_mul]
    exact iff_of_false hn (neg_ne_self.mpr hy)

end Nyll.NeukirchUchida.Horizontal
