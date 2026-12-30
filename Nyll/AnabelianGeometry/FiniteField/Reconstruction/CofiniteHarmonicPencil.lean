/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CanonicalPencil
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CofiniteAdditiveCoordinates
public import Mathlib.Algebra.Ring.Equiv

/-!
# Recovering a semilinear coordinate on a canonical pencil

The two coordinates use the two chosen points at infinity. After the
additive step, surjectivity follows from cofinite agreement and
subtraction in the target. No algebraicity assumption on the fields
is needed.
-/

public section

namespace AnabelianGeometry.FiniteField

open Filter

variable {K L : Type*} [Field K] [Infinite K] [Field L]

private theorem surjective_of_cofinite_mul (f : K ≃ L) (σ : K →+* L) (c : L) (hc : c ≠ 0)
    (h : ∀ᶠ x in cofinite, f x = σ x * c) : Function.Surjective σ := by
  intro b
  let g (x : K) := f.symm (f x + b * c)
  have hg : Function.Injective g := fun _ _ e => f.injective (add_right_cancel (f.symm.injective e))
  obtain ⟨x, hx, hy⟩ := (h.and (hg.tendsto_cofinite.eventually h)).exists
  refine ⟨g x - x, mul_right_cancel₀ hc ?_⟩
  have he : f (g x) = f x + b * c := f.apply_symm_apply _
  rw [map_sub, sub_mul, ← hy, ← hx, he, add_sub_cancel_left]

/-- The cofinite midpoint tests in two reciprocal charts determine a
single field isomorphism and a nonzero scaling off a finite set. -/
theorem exists_fieldEquiv_of_cofinite_midpoints (f : K ≃ L) (ho : (2 : L) ≠ 0)
    (h : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, f x + f y = 2 * f ((x + y) / 2))
    (h' : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite,
      (f x⁻¹)⁻¹ + (f y⁻¹)⁻¹ = 2 * (f ((x + y) / 2)⁻¹)⁻¹) :
    ∃ (σ : K ≃+* L) (c : L), c ≠ 0 ∧ ∀ᶠ x in cofinite, f x = σ x * c := by
  obtain ⟨A, a, hA, ha⟩ := exists_addHom_of_cofinite_sum f (fun t => 2 * f (t / 2)) f.injective h
  let g (x : K) := (f x⁻¹)⁻¹
  have hg : Function.Injective g :=
    fun _ _ he => inv_injective (f.injective (inv_injective he))
  obtain ⟨B, b, -, hb⟩ := exists_addHom_of_cofinite_sum g (fun t => 2 * g (t / 2)) hg h'
  have hinv : ∀ᶠ t in cofinite, B t⁻¹ + b = (A t + a)⁻¹ := by
    have hi : Function.Injective (fun t : K => t⁻¹) := inv_injective
    filter_upwards [ha, hi.tendsto_cofinite.eventually hb] with t ht hu
    rw [← hu, ← ht]
    exact congrArg (fun x => (f x)⁻¹) (inv_inv t)
  obtain ⟨rfl, rfl, σ, hσ⟩ := fieldMap_of_affine_inverse_coordinates A B hA ho a b hinv
  have hc : A 1 ≠ 0 := fun e => one_ne_zero (hA (e.trans A.map_zero.symm))
  have hc' : ∀ᶠ x in cofinite, f x = σ x * A 1 := by
    filter_upwards [ha] with x hx
    rw [hx, add_zero, hσ x]
  have hinj : Function.Injective σ := by
    intro s t e
    apply hA
    rw [hσ s, hσ t, e]
  exact ⟨RingEquiv.ofBijective σ ⟨hinj, surjective_of_cofinite_mul f σ _ hc hc'⟩,
    A 1, hc, hc'⟩

end AnabelianGeometry.FiniteField
