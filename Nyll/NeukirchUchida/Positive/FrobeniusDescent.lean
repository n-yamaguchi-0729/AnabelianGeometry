/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Perfection
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # Uniform descent from the perfection by a Frobenius power -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IntermediateField

variable {D E A : Type*} [Field D] [Field E] [Field A] [Algebra E A]
    (l : Type*) [Field l] [Finite l] [Algebra l D] [Algebra.EssFiniteType l D]
    (p : ℕ) [ExpChar E p]

include l in
/-- A single Frobenius power carries an entire finitely generated
subfield of the perfection back into the original field. The
coefficient field of the subfield may differ from that of the base. -/
theorem embedding_of_perfection (i : D →+* A) (hi : ∀ x, i x ∈ perfectClosure E A) :
    ∃ (n : ℕ) (j : D →+* E), ∀ x, algebraMap E A (j x) = i x ^ p ^ n := by
  have := expChar_of_injective_algebraMap (algebraMap E A).injective p
  let f := algebraMap E A
  have hp (x : D) : ∀ᶠ n : ℕ in atTop, i x ^ p ^ n ∈ f.fieldRange := by
    obtain ⟨m, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).mp (hi x)
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨y ^ p ^ r, by rw [map_pow, hy, pow_add, pow_mul]⟩
  obtain ⟨s, hs, he⟩ := fg_def.mp (fg_top l D)
  have ht := hs.union (Set.finite_range (algebraMap l D))
  obtain ⟨n, hn⟩ := (ht.eventually_all.mpr (fun x _ ↦ hp x)).exists
  let j := (iterateFrobenius A p n).comp i
  have hj (x : D) : j x ∈ f.fieldRange := by
    have hx : x ∈ adjoin l s := he.symm ▸ mem_top
    induction hx using adjoin_induction with
    | mem a ha => exact hn a (Or.inl ha)
    | algebraMap c => exact hn _ (Or.inr ⟨c, rfl⟩)
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | inv a _ ha => rw [map_inv₀]; exact inv_mem ha
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  let t := j.codRestrict f.fieldRange hj
  exact ⟨n, f.rangeRestrictFieldEquiv.symm.toRingHom.comp t,
    fun x ↦ f.rangeRestrictFieldEquiv_apply_symm_apply (t x)⟩

end Nyll.NeukirchUchida.Positive
