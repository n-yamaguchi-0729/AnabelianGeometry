/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index

/-!
# Tangents for sections with even divisor

At each place pick a section attaining the order bound. Its diagonal
variation bounds its own first-order change. Each mixed variation then
bounds the other section's change at the same place.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open AlgebraicCurve

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
    {D E : Divisor k F} {a : F} {r : ℕ}

private theorem tight_section
    (v : Place k F) (h : ¬ LSpace E ≤ LSpace (E - Finsupp.single v 1))
    {x : Fin r → F} (hs : Submodule.span k (Set.range x) = LSpace E) :
    ∃ i, x i ≠ 0 ∧ v.ord (x i) = -E v := by
  by_contra! hn
  apply h
  refine hs.ge.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  by_cases hi : x i = 0
  · rw [hi]; exact Submodule.zero_mem _
  have hx := (mem_lSpace_iff_ord.mp
    (hs.le (Submodule.subset_span (Set.mem_range_self i)))).resolve_left hi
  refine mem_lSpace_iff_ord.mpr (.inr fun w ↦ ?_)
  rw [sub_apply]
  by_cases hw : w = v
  · subst w
    rw [Finsupp.single_eq_same]
    have := hn i hi
    have := hx v
    omega
  rw [Finsupp.single_eq_of_ne hw, sub_zero]
  exact hx w

private theorem product_bound (v : Place k F) (ha : a ≠ 0)
    (he : v.ord a + (D + D) v = E v + E v) {x y : F}
    (hx : x ∈ v.valuationBall (E v)) (hy : y ∈ v.valuationBall (E v)) :
    a * x * y ∈ v.valuationBall ((D + D) v) := by
  by_cases hx₀ : x = 0
  · rw [hx₀, mul_zero, zero_mul]; exact Submodule.zero_mem _
  by_cases hy₀ : y = 0
  · rw [hy₀, mul_zero]; exact Submodule.zero_mem _
  have := (v.adicValuation_le_exp_iff.mp hx).resolve_left hx₀
  have := (v.adicValuation_le_exp_iff.mp hy).resolve_left hy₀
  apply v.adicValuation_le_exp_iff.mpr
  right
  rw [v.ord_mul (mul_ne_zero ha hx₀) hy₀, v.ord_mul ha hx₀]
  omega

private theorem bound_of_tight (v : Place k F) (ha : a ≠ 0)
    (he : v.ord a + (D + D) v = E v + E v) {x y : F}
    (hx : x ≠ 0) (ht : v.ord x = -E v) (h : a * x * y ∈ v.valuationBall ((D + D) v)) :
    y ∈ v.valuationBall (E v) := by
  by_cases hy : y = 0
  · rw [hy]; exact Submodule.zero_mem _
  have hu := (v.adicValuation_le_exp_iff.mp h).resolve_left (mul_ne_zero (mul_ne_zero ha hx) hy)
  rw [v.ord_mul (mul_ne_zero ha hx) hy, v.ord_mul ha hx] at hu
  exact v.adicValuation_le_exp_iff.mpr (.inr (by omega))

/-- The product pairing on the twisted section space takes values in the
fixed space of twice the pole divisor. -/
theorem section_product (ha : a ≠ 0)
    (he : ∀ v : Place k F, v.ord a + (D + D) v = E v + E v) (x y : LSpace E) :
    a * x.val * y.val ∈ LSpace (D + D) :=
  fun v ↦ product_bound v ha (he v) (x.property v) (y.property v)

/-- A tangent vector satisfying the linearized product bounds consists
entirely of sections. -/
theorem section_tangent [CharZero k] (ha : a ≠ 0)
    (he : ∀ v : Place k F, v.ord a + (D + D) v = E v + E v)
    (h : ∀ v, ¬ LSpace E ≤ LSpace (E - Finsupp.single v 1))
    (x : Fin r → F) (hs : Submodule.span k (Set.range x) = LSpace E)
    (y : Fin r → F) (hy : ∀ i j, a * x i * y j + a * x j * y i ∈ LSpace (D + D))
    (j : Fin r) : y j ∈ LSpace E := by
  intro v
  obtain ⟨i, hi, ht⟩ := tight_section v (h v) hs
  have hd : a * x i * y i ∈ LSpace (D + D) := by
    have h₂ : (2 : k) • (a * x i * y i) ∈ LSpace (D + D) := by
      rw [two_smul]; exact hy i i
    simpa only [inv_smul_smul₀ (two_ne_zero : (2 : k) ≠ 0)] using
      (LSpace (D + D)).smul_mem (2 : k)⁻¹ h₂
  have hxi : x j ∈ LSpace E := hs.le (Submodule.subset_span (Set.mem_range_self j))
  have hyi := bound_of_tight v ha (he v) hi ht (hd v)
  have hcross := product_bound v ha (he v) (hxi v) hyi
  exact bound_of_tight v ha (he v) hi ht
    (((v.valuationBall _).add_mem_iff_left hcross).mp (hy i j v))

end Nyll.NeukirchUchida.Horizontal
