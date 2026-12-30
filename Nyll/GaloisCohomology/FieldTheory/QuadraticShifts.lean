/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Distinguishing two elements by a quadratic shift -/

public section

universe u

namespace FiniteField

variable {F : Type u} [Field F] [Finite F]

/-- In odd characteristic the quadratic characters of linear shifts
distinguish any two elements of a finite field. -/
theorem eq_of_shift_products_square (hp : ringChar F ≠ 2) {x y : F}
    (h : ∀ z : F, IsSquare ((x - z) * (y - z))) : x = y := by
  by_contra hne
  obtain ⟨t, ht⟩ := exists_nonsquare hp
  have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr fun he ↦ ht ⟨1, he.symm.trans (one_mul 1).symm⟩
  let z := (x - t * y) / (1 - t)
  have hz : x - z = t * (y - z) := by
    dsimp only [z]
    field_simp
    ring
  have hy : y - z ≠ 0 := by
    intro he
    rw [he, mul_zero] at hz
    exact hne ((sub_eq_zero.mp hz).trans (sub_eq_zero.mp he).symm)
  obtain ⟨w, hw⟩ := h z
  apply ht
  refine ⟨w / (y - z), ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy), ← hw, hz, mul_assoc]

end FiniteField
