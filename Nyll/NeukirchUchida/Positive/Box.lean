/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-! # Finite polynomial boxes for a field of finite type -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open Module
namespace Fermat

variable {ι : Type*} [Fintype ι] {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The box of polynomials of degree at most `n` in each of the chosen
generators. Relations among the generators are allowed. -/
def box (k : Type*) [Field k] [Algebra k F] (g : ι → F) (n : ℕ) : Submodule k F :=
  Submodule.span k {x | ∃ d : ι → ℕ, (∀ j, d j ≤ n) ∧ ∏ j, g j ^ d j = x}

variable (k) (g : ι → F) {m n : ℕ}

theorem monomial {d : ι → ℕ} (h : ∀ j, d j ≤ n) :
    ∏ j, g j ^ d j ∈ box k g n :=
  Submodule.subset_span ⟨d, h, rfl⟩

theorem box_mono : Monotone (box k g) := by
  intro n m h
  exact Submodule.span_mono fun _ ⟨d, hd, he⟩ ↦ ⟨d, fun j ↦ (hd j).trans h, he⟩

/-- Over a finite field every box is finite. -/
theorem finite_box [Finite k] (n : ℕ) : Set.Finite (box k g n : Set F) := by
  let f (d : ι → Fin (n + 1)) := ∏ j, g j ^ (d j : ℕ)
  have h : Set.Finite {x | ∃ d : ι → ℕ, (∀ j, d j ≤ n) ∧ ∏ j, g j ^ d j = x} := by
    apply (Set.finite_range f).subset
    exact fun _ ⟨d, hd, he⟩ ↦ ⟨fun j ↦ ⟨d j, Nat.lt_succ_of_le (hd j)⟩, he⟩
  have : Module.Finite k (box k g n) := Module.Finite.span_of_finite k h
  exact Set.finite_coe_iff.mp (Module.finite_of_finite k (M := box k g n))

theorem one_mem (n : ℕ) : (1 : F) ∈ box k g n := by
  simpa using monomial k g (d := fun _ ↦ 0) (fun _ ↦ Nat.zero_le n)

theorem generator_mem (j : ι) : g j ∈ box k g 1 := by
  classical
  have h (i : ι) : (if i = j then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  simpa [pow_ite] using monomial k g (d := fun i ↦ if i = j then 1 else 0) h

variable {k g}

theorem mul_mem {x y : F} (hx : x ∈ box k g m) (hy : y ∈ box k g n) :
    x * y ∈ box k g (m + n) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y h₁ h₂ =>
    obtain ⟨d, hd, rfl⟩ := h₁
    obtain ⟨e, he, rfl⟩ := h₂
    rw [← Finset.prod_mul_distrib]
    simp_rw [← pow_add]
    exact monomial k g (d := fun j ↦ d j + e j) (fun j ↦ Nat.add_le_add (hd j) (he j))
  | zero_left => rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right => rw [mul_zero]; exact Submodule.zero_mem _
  | add_left _ _ _ _ _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
  | add_right _ _ _ _ _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul_left c _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | smul_right c _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

end Fermat

end Nyll.NeukirchUchida.Positive
