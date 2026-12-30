/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.QuadraticShifts
public import Nyll.NeukirchUchida.Horizontal.NumberField
public import Nyll.NeukirchUchida.Horizontal.ResidueKummer

/-! # Quadratic separation over finitely generated characteristic-zero fields -/

public section

universe u

open IsLocalRing

namespace Nyll.NeukirchUchida.Absolute

variable {K : Type u} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

/-- The quadratic characters of integral linear shifts distinguish two
elements of any finitely generated field of characteristic zero, even
when the shifts are tested after a further finite extension. -/
theorem eq_of_shift_products_square {x y : K}
    (h : ∀ d n : ℤ, IsSquare (((d : K) * x - n) * ((d : K) * y - n))) :
    x = y := by
  by_contra hne
  obtain ⟨V, hV, hs⟩ := Horizontal.exists_integral_numberField
    ({x, y, (x - y)⁻¹} : Set K) (Set.toFinite _)
  let a : V := ⟨x, hs (Set.mem_insert _ _)⟩
  let b : V := ⟨y, hs (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
  let c : V := ⟨(x - y)⁻¹, hs (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
  have hu : IsUnit (a - b) :=
    IsUnit.of_mul_eq_one c (Subtype.ext (mul_inv_cancel₀ (sub_ne_zero.mpr hne)))
  apply (residue_ne_zero_iff_isUnit _).mpr hu
  rw [map_sub, sub_eq_zero]
  apply NumberField.eq_of_shift_products_square
  intro d n
  let z : V := ((d : V) * a - n) * ((d : V) * b - n)
  obtain ⟨w, hw⟩ := h d n
  have hz : (z : K) = w * w := by
    change V.subtype (((d : V) * a - n) * ((d : V) * b - n)) = w * w
    simp only [map_mul, map_sub, map_intCast]
    exact hw
  have hw' : w ∈ V := Horizontal.mem_of_pow_mem V (n := 2) (by rw [sq, ← hz]; exact z.prop)
  have ht : IsSquare z := ⟨⟨w, hw'⟩, Subtype.ext hz⟩
  simpa only [z, map_mul, map_sub, map_intCast] using ht.map (residue V)

end Nyll.NeukirchUchida.Absolute
