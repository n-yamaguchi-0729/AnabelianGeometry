/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# An integral test on number field residues

Take the order at two of the absolute norm. Comparing these tests at
different places after multiplying by the opposite residue degree cancels
algebraic constants.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Module

variable {C E : Type*} [Field C] [Field E] [NumberField C] [NumberField E]

/-- The order at two of the absolute norm. -/
noncomputable def normOrder (x : E) : ℤ := padicValRat 2 (Algebra.norm ℚ x)

theorem normOrder_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    normOrder (x * y) = normOrder x + normOrder y := by
  unfold normOrder
  rw [map_mul, padicValRat.mul (Algebra.norm_ne_zero_iff.mpr hx)
    (Algebra.norm_ne_zero_iff.mpr hy)]

theorem normOrder_congr {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ}
    (h : ∃ z, z ^ n = x / y) : (n : ℤ) ∣ normOrder x - normOrder y := by
  obtain ⟨z, hz⟩ := h
  have he := congrArg (normOrder (E := E)) ((eq_div_iff hy).mp hz)
  have hz' : z ^ n ≠ 0 := hz.symm ▸ div_ne_zero hx hy
  rw [normOrder_mul hz' hy] at he
  refine ⟨normOrder z, ?_⟩
  rw [← he, add_sub_cancel_right, normOrder, map_pow, padicValRat.pow]
  rfl

theorem normOrder_map (f : C →+* E) (x : C) :
    (finrank ℚ C : ℤ) * normOrder (f x) = (finrank ℚ E : ℤ) * normOrder x := by
  let : Algebra C E := f.toAlgebra
  have : FiniteDimensional C E := FiniteDimensional.right ℚ _ _
  change _ * normOrder (algebraMap C E x) = _
  unfold normOrder
  rw [← Algebra.norm_norm (S := C), Algebra.norm_algebraMap, map_pow, padicValRat.pow,
    ← finrank_mul_finrank ℚ C E, Nat.cast_mul, mul_assoc]

theorem normOrder_two_pow (k : ℕ) :
    normOrder ((2 : E) ^ k) = (finrank ℚ E : ℤ) * k := by
  have ht : padicValRat 2 2 = 1 := by simpa using padicValRat.self (show 1 < 2 by decide)
  have h := normOrder_map (algebraMap ℚ E) ((2 : ℚ) ^ k)
  rw [map_pow, map_ofNat, Module.finrank_self, Nat.cast_one, one_mul] at h
  rw [h, normOrder, Algebra.norm_self, MonoidHom.id_apply, padicValRat.pow, ht, mul_one]

end Nyll.NeukirchUchida.Horizontal
