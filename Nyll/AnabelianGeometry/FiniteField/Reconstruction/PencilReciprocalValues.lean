/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilOppositeValues
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CompletePencilValues
public import Nyll.AnabelianGeometry.FunctionField.CofiniteValueExtension

/-! # Value comparisons in the two reciprocal pencil charts -/

public section

namespace AlgebraicCurve.Divisor

open Filter AnabelianGeometry.FunctionField

variable {K F G : Type*} [Field K] [Field F] [Algebra K F]
  [Field G] [Algebra K G] {x : F} {y : G} {P : Place K F}

private theorem zero_of_same_order {v : Place K F} {w : Place K G}
    (hx : x ≠ 0) (hv : v.HasValue x 0) (ho : w.ord y = v.ord x) : w.HasValue y 0 := by
  rw [Place.hasValue_iff_vanishesAt_sub, map_zero, sub_zero, Place.vanishesAt_iff] at hv ⊢
  rw [ho]
  exact Or.inr (hv.resolve_left hx)

variable [IsAlgClosed K] [IsCurveOver K F]

/-- The reciprocal chart is defined using the same permutation f.
The value zero is determined by the orders. -/
theorem reciprocal_chart_values (e : Place K F ≃ Place K G) (hp : P.ord x < 0)
    (ho : ∀ v, (e v).ord y = v.ord x) (f : K ≃ K)
    (hv : ∀ (v : Place K F) (t : K), v.HasValue x t → (e v).HasValue y (f t)) :
    ∀ (v : Place K F) (t : K), v.HasValue x⁻¹ t → (e v).HasValue y⁻¹ (f t⁻¹)⁻¹ := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [Place.ord_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨v, h⟩ := Place.exists_hasValue_of_pole hp 0
  have h0 : f 0 = 0 := (hv v 0 h).unique (zero_of_same_order hx h (ho v))
  intro w t hw
  by_cases ht : t = 0
  · rw [ht, inv_zero, h0, inv_zero]
    rw [ht] at hw
    exact zero_of_same_order (inv_ne_zero hx) hw (by rw [Place.ord_inv, Place.ord_inv, ho])
  have hne : f t⁻¹ ≠ 0 := (f.injective.ne (inv_ne_zero ht)).trans_eq h0
  have h' := hw.inv ht
  rw [inv_inv] at h'
  exact (hv w _ h').inv hne

/-- Pulling back a cofinite scalar condition by a nonconstant function
with a pole gives a cofinite condition on places. -/
theorem eventually_pencil_value (hp : P.ord x < 0) {U : K → Prop}
    (hu : ∀ᶠ t in cofinite, U t) :
    ∀ᶠ v : Place K F in cofinite, ∃ t : K, v.HasValue x t ∧ U t := by
  have hs : {t | ¬ U t}.Finite := hu
  have hf := hs.biUnion fun t _ =>
    HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := K) (x - algebraMap K F t)
  have h0 := HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := K) x
  filter_upwards [h0.eventually_cofinite_notMem, hf.eventually_cofinite_notMem] with v hv hn
  have he : v.ord x = 0 := not_not.mp hv
  obtain ⟨t, ht⟩ := exists_value_of_no_pole (not_lt.mpr he.ge)
  refine ⟨t, ht, ?_⟩
  by_contra hu'
  rw [Place.hasValue_iff_vanishesAt_sub, Place.vanishesAt_iff] at ht
  exact hn (Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨hu',
    (ht.resolve_left (sub_scalar_ne_zero_at_pole hp t)).ne'⟩⟩)

/-- Absorb the coefficient of a semilinear scalar coordinate in the
target function and retain its values at the corresponding places. -/
theorem cofinite_values_of_scaled_coordinate (e : Place K F ≃ Place K G) (hp : P.ord x < 0)
    (f : K → K) (hv : ∀ (v : Place K F) (t : K), v.HasValue x t → (e v).HasValue y (f t))
    (σ : K ≃+* K) (c : K) (hc : c ≠ 0) (hs : ∀ᶠ t in cofinite, f t = σ t * c) :
    CofiniteValueCorrespondence σ.toRingHom e x (y / algebraMap K G c) := by
  filter_upwards [eventually_pencil_value hp hs] with v h
  obtain ⟨t, ht, h'⟩ := h
  refine ⟨t, ht, ?_⟩
  have hw := quotient_value (hv v t ht) ((e v).hasValue_algebraMap c) hc
  rw [h', mul_div_cancel_right₀ _ hc] at hw
  exact hw

end AlgebraicCurve.Divisor
