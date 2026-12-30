/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Box

/-! # Common denominators in polynomial boxes -/

public section

namespace Nyll.NeukirchUchida.Positive

open Module
namespace Fermat

variable {ι : Type*} [Fintype ι] {k F : Type*} [Field k] [Field F] [Algebra k F]

variable {g : ι → F}

private theorem denominator (h : IntermediateField.adjoin k (Set.range g) = ⊤) (x : F) :
    ∃ (n : ℕ) (d : F), d ≠ 0 ∧ d ∈ box k g n ∧ d * x ∈ box k g n := by
  have hx : x ∈ IntermediateField.adjoin k (Set.range g) := h.symm ▸ IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨1, 1, one_ne_zero, one_mem k g 1, by rw [one_mul]; exact generator_mem k g i⟩
  | algebraMap c =>
    refine ⟨0, 1, one_ne_zero, one_mem k g 0, ?_⟩
    simpa only [Algebra.smul_def, mul_one, one_mul] using
      (box k g 0).smul_mem c (one_mem k g 0)
  | add x y _ _ h₁ h₂ =>
    obtain ⟨n, d, hd, hd', hx⟩ := h₁
    obtain ⟨m, e, he, he', hy⟩ := h₂
    refine ⟨n + m, d * e, mul_ne_zero hd he, mul_mem hd' he', ?_⟩
    rw [mul_add, mul_right_comm, mul_assoc d e y]
    exact Submodule.add_mem _ (mul_mem hx he') (mul_mem hd' hy)
  | inv x _ hx =>
    obtain ⟨n, d, hd, hd', hx⟩ := hx
    by_cases hz : x = 0
    · exact ⟨n, d, hd, hd', by rw [hz, inv_zero, mul_zero]; exact Submodule.zero_mem _⟩
    exact ⟨n, d * x, mul_ne_zero hd hz, hx, by rw [mul_inv_cancel_right₀ hz]; exact hd'⟩
  | mul x y _ _ h₁ h₂ =>
    obtain ⟨n, d, hd, hd', hx⟩ := h₁
    obtain ⟨m, e, he, he', hy⟩ := h₂
    exact ⟨n + m, d * e, mul_ne_zero hd he, mul_mem hd' he',
      by rw [mul_mul_mul_comm]; exact mul_mem hx hy⟩

/-- A nonzero scalar puts any prescribed finite set in a single box. -/
theorem denominators (h : IntermediateField.adjoin k (Set.range g) = ⊤)
    {s : Set F} (hs : s.Finite) :
    ∃ (n : ℕ) (d : F), d ≠ 0 ∧ d ∈ box k g n ∧ ∀ x ∈ s, d * x ∈ box k g n := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, one_mem k g 0, fun _ h ↦ h.elim⟩
  | @insert x s _ _ ih =>
    obtain ⟨n, d, hd, hd', hx⟩ := denominator h x
    obtain ⟨m, e, he, he', hs⟩ := ih
    refine ⟨n + m, d * e, mul_ne_zero hd he, mul_mem hd' he', ?_⟩
    rintro y (rfl | hy)
    · rw [mul_right_comm]
      exact mul_mem hx he'
    rw [mul_assoc]
    exact mul_mem hd' (hs y hy)

end Fermat

end Nyll.NeukirchUchida.Positive
