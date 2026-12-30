/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.IntegralQuotient
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Clearing denominators by separation of points

A finite set with a separating algebra of integral coordinates has a
nonzero common denominator for all functions. This supplies the spanning
condition for descent without choosing a rational basis.
-/

public section

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Products of coordinate differences interpolate multiples of point
indicators. A single denominator works for every function. -/
theorem exists_denominator_of_separates
    {R X : Type*} [CommRing R] [IsDomain R] [Finite X]
    (D : Subalgebra R (X → R))
    (sep : ∀ x y : X, x ≠ y → ∃ f ∈ D, f x ≠ f y) :
    ∃ a : R, a ≠ 0 ∧ ∀ f : X → R, a • f ∈ D := by
  classical
  let _ := Fintype.ofFinite X
  have step (x y : X) : ∃ f ∈ D, f x ≠ 0 ∧ (x ≠ y → f y = 0) := by
    by_cases h : x = y
    · exact ⟨1, D.one_mem, one_ne_zero, fun hn => (hn h).elim⟩
    obtain ⟨f, hf, hne⟩ := sep x y h
    exact ⟨f - algebraMap R (X → R) (f y), D.sub_mem hf (D.algebraMap_mem _),
      sub_ne_zero.mpr hne, fun _ => sub_self _⟩
  choose g hg gn gz using step
  let b (x : X) := ∏ y : X, g x y
  have hb (x : X) : b x ∈ D := D.prod_mem fun y _ => hg x y
  have nb (x : X) : b x x ≠ 0 := by
    unfold b
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun y _ => gn x y
  have zb (x y : X) (h : x ≠ y) : b x y = 0 := by
    unfold b
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ y) (gz x y h)
  let d (x : X) := b x x
  refine ⟨∏ x : X, d x, Finset.prod_ne_zero_iff.mpr (fun x _ => nb x), ?_⟩
  intro f
  let c (x : X) := (∏ y ∈ Finset.univ.erase x, d y) * f x
  have eq : (∏ x : X, d x) • f = ∑ x : X, c x • b x := by
    funext y
    rw [Finset.sum_apply, Finset.sum_eq_single y]
    · change (∏ x : X, d x) * f y = c y * d y
      unfold c
      rw [mul_right_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ y)]
    · intro x _ h
      rw [Pi.smul_apply, zb x y h, smul_zero]
    · exact fun h => (h (Finset.mem_univ y)).elim
  rw [eq]
  exact D.sum_mem fun x _ => D.smul_mem (hb x) (c x)

end AnabelianGeometry.ArithmeticIsomorphisms
