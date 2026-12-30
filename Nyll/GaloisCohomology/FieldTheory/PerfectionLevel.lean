/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

/-! # Uniform Frobenius levels for finite families in a perfection -/

public section

universe u

open IntermediateField

namespace FieldTheory

variable {F : Type u} {Ω ι : Type*} [Field F] [Field Ω] [Algebra F Ω] [Finite ι]

/-- A finite family of elements of a relative perfection descends to
the ground field after one common iterate of Frobenius. -/
theorem exists_frobenius_level (p : ℕ) [ExpChar F p] [ExpChar Ω p] {y : ι → Ω}
    (h : ∀ i, y i ∈ perfectClosure F Ω) :
    ∃ m : ℕ, ∀ i, ∃ z : F, algebraMap F Ω z = iterateFrobenius Ω p m (y i) := by
  let := Fintype.ofFinite ι
  choose f hf using fun i ↦ (mem_perfectClosure_iff_pow_mem p).mp (h i)
  refine ⟨Finset.univ.sup f, fun i ↦ ?_⟩
  obtain ⟨z, hz⟩ := hf i
  have hle : f i ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ i)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨z ^ p ^ d, ?_⟩
  rw [map_pow, hz, iterateFrobenius_def, hd, pow_add, pow_mul]

end FieldTheory
