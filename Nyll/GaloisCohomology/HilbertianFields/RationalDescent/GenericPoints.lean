/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Rational points of a principal open set

The coefficients defining the open set may lie in an extension of the
ground field. Over an infinite ground field, its rational points still
detect polynomial identities, even with infinitely many variables.
-/

@[expose] public section

namespace HilbertianFields.RationalDescent

open MvPolynomial

variable {F L ι : Type*} [Field F] [Field L] [Algebra F L]

/-- A property holds on the ground-field points off the zero set of
a nonzero polynomial with coefficients in the extension. -/
def OnOpen (L : Type*) [Field L] [Algebra F L] (P : (ι → F) → Prop) : Prop :=
  ∃ D : MvPolynomial ι L, D ≠ 0 ∧ ∀ t : ι → F, eval (algebraMap F L ∘ t) D ≠ 0 → P t

namespace OnOpen

variable {P Q : (ι → F) → Prop}

/-- A nonzero polynomial is nonvanishing on its principal open set. -/
theorem ne_zero {D : MvPolynomial ι L} (hD : D ≠ 0) :
    OnOpen L fun t : ι → F ↦ eval (algebraMap F L ∘ t) D ≠ 0 :=
  ⟨D, hD, fun _ h ↦ h⟩

/-- A pointwise consequence holds on the same principal open set. -/
theorem mono (h : OnOpen L P) (hPQ : ∀ t, P t → Q t) : OnOpen L Q := by
  obtain ⟨D, hD, hP⟩ := h
  exact ⟨D, hD, fun t ht ↦ hPQ t (hP t ht)⟩

/-- Two generic conditions hold simultaneously off a single hypersurface. -/
theorem and (hP : OnOpen L P) (hQ : OnOpen L Q) : OnOpen L fun t ↦ P t ∧ Q t := by
  obtain ⟨D, hD, hp⟩ := hP
  obtain ⟨B, hB, hq⟩ := hQ
  refine ⟨D * B, mul_ne_zero hD hB, fun t ht ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at ht
  exact ⟨hp t ht.1, hq t ht.2⟩

variable [Infinite F]

/-- Ground-field points of a nonempty principal open set detect equality
of polynomials over the extension. -/
theorem polynomial_eq {p q : MvPolynomial ι L} (h : OnOpen L fun t : ι → F ↦
    eval (algebraMap F L ∘ t) p = eval (algebraMap F L ∘ t) q) : p = q := by
  obtain ⟨D, hD, he⟩ := h
  apply mul_right_cancel₀ hD
  apply MvPolynomial.funext_set (fun _ ↦ Set.range (algebraMap F L))
    (fun _ ↦ Set.infinite_range_of_injective (algebraMap F L).injective)
  intro y hy
  choose t ht using fun i ↦ hy i (Set.mem_univ i)
  have hyt : algebraMap F L ∘ t = y := funext ht
  rw [map_mul, map_mul]
  by_cases h0 : eval y D = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [← hyt] at h0 ⊢
    rw [he t h0]

/-- A generic condition is attained at some ground-field point. -/
theorem exists_point (h : OnOpen L P) : ∃ t, P t := by
  obtain ⟨D, hD, hd⟩ := h
  by_contra hn
  apply hD
  apply polynomial_eq (F := F)
  refine ⟨D, hD, fun t ht ↦ ?_⟩
  exact (hn ⟨t, hd t ht⟩).elim

end OnOpen

end HilbertianFields.RationalDescent
