/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionZeroDivisor
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaIntersection
public import Nyll.JacobianVarieties.Generalized.SinglePoint
public import Nyll.JacobianVarieties.Generalized.ModulusClassAbel

/-! # Point separation by two or more marks, including genus zero -/

public section

universe u

namespace AlgebraicCurve.Modulus

open Divisor

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] {m : Modulus K F} {x y : Place K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

private theorem eq_of_principal_point_difference (hr : 2 ≤ m.support.card)
    (h : pt[x] - pt[y] ∈ m.principal) : x = y := by
  obtain ⟨f, hf, ho⟩ := h
  have hv : f = 1 := by
    by_contra hn
    have hn' := sub_ne_zero.mpr hn
    have hmem : f ∈ LSpace pt[y] := by
      rw [← effective_divOf_add_iff hf.ne_zero,
        show divOf (K := K) f = pt[x] - pt[y] from
          Finsupp.ext fun v => (divOf_coeff f v).trans (ho v).symm, sub_add_cancel]
      exact Finsupp.single_nonneg.mpr zero_le_one
    let D := divOf (K := K) (f - 1) + pt[y]
    have hd : 0 ≤ D :=
      (effective_divOf_add_iff hn').mpr ((LSpace pt[y]).sub_mem hmem
        (lSpace_mono (Finsupp.single_nonneg.mpr zero_le_one) one_mem_lSpace_zero))
    have hs : m.support ⊆ D.support := by
      intro v hv
      have hmv := Finsupp.mem_support_iff.mp hv
      have hu := (v.congruentOne_one_iff_hasValue f).mp ((hf.2 v hmv).mono
        (Nat.pos_of_ne_zero hmv))
      rw [Place.hasValue_iff_vanishesAt_sub, map_one, Place.vanishesAt_iff] at hu
      have h₁ := hu.resolve_left hn'
      apply Finsupp.mem_support_iff.mpr
      unfold D
      rw [add_apply, divOf_coeff]
      have h₂ : 0 ≤ pt[y] v :=
        (show (0 : Divisor K F) ≤ pt[y] from Finsupp.single_nonneg.mpr zero_le_one) v
      omega
    have hb := support_card_le_degree hd
    have hc := Finset.card_le_card hs
    have he : D.degree = 1 := by
      unfold D
      rw [map_add, degree_divOf, zero_add, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
        Nat.cast_one, mul_one]
    omega
  apply Finsupp.single_left_injective (M := ℤ) one_ne_zero
  apply sub_eq_zero.mp
  exact Finsupp.ext fun v => (ho v).trans (by rw [hv, Place.ord_one, zero_apply])

/-- The Abel map with any modulus supported on at least two points is
injective away from that modulus. A nonconstant function with one simple
pole cannot take the value one at two distinct points. -/
theorem eq_of_classAbel_of_two_marks (hr : 2 ≤ m.support.card)
    (b : Place K F) (hb : m b = 0) (db : b.deg = 1) (hx : m x = 0) (hy : m y = 0)
    (he : m.classAbel b hb db x = m.classAbel b hb db y) : x = y := by
  have ha : pt[x] - pt[y] ∈ m.divAway := by
    intro v hv
    rw [sub_apply, Finsupp.single_eq_of_ne (show v ≠ x from fun h => hv (h ▸ hx)),
      Finsupp.single_eq_of_ne (show v ≠ y from fun h => hv (h ▸ hy)), sub_zero]
  have hd : Divisor.degree (pt[x] - pt[y]) = 0 := by
    rw [map_sub, degree_single, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      IsCurveOver.deg_eq_one_of_isAlgClosed, sub_self]
  let D : m.divAwayZero := ⟨pt[x] - pt[y], ha, mem_degZero.mpr hd⟩
  have hz : m.mkZero D = 0 := by
    rw [← m.evaluation_classAbel_degreeZero b hb db]
    change Divisor.evaluation _ (pt[x] - pt[y]) = 0
    rw [map_sub, evaluation_single, evaluation_single, he, sub_self]
  have hq : m.mkZero D = 0 ↔ pt[x] - pt[y] ∈ m.principal := QuotientAddGroup.eq_zero_iff D
  exact eq_of_principal_point_difference hr (hq.mp hz)

end AlgebraicCurve.Modulus
