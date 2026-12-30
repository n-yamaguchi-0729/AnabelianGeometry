/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Evaluation.Value

/-!
# Fibers over finite scalars

A pole of positive degree gives a place in every finite fiber. The
argument uses the degree of principal divisors in all characteristics.
-/

public section

namespace AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {x : F} {q : Place K F}

/-- A pole persists, with its multiplicity, after subtracting a constant. -/
theorem ord_sub_scalar_of_pole (h : q.ord x < 0) (a : K) :
    q.ord (x - algebraMap K F a) = q.ord x := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [ord_zero] at h
    exact lt_irrefl _ h
  by_cases ha : a = 0
  · rw [ha, map_zero, sub_zero]
  rw [sub_eq_add_neg, ← map_neg]
  exact q.ord_add_eq_of_lt hx ((map_ne_zero_iff _ (algebraMap K F).injective).mpr
    (neg_ne_zero.mpr ha)) (by rw [q.ord_algebraMap]; exact h)

/-- A function with a pole on a geometric curve takes every scalar value. -/
theorem exists_hasValue_of_pole [IsAlgClosed K] [IsCurveOver K F]
    (h : q.ord x < 0) (a : K) : ∃ v : Place K F, v.HasValue x a := by
  have : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  have ht : q.ord (x - algebraMap K F a) < 0 := (ord_sub_scalar_of_pole h a).trans_lt h
  have hn : x - algebraMap K F a ≠ 0 := by
    intro he
    rw [he, ord_zero] at ht
    exact lt_irrefl _ ht
  have hq : 0 < q.deg := by rw [IsCurveOver.deg_eq_one_of_isAlgClosed]; exact Nat.one_pos
  obtain ⟨v, hv⟩ := HasPrincipalDivisors.exists_ord_pos_of_ord_neg hn ht hq
  exact ⟨v, (v.hasValue_iff_vanishesAt_sub x a).mpr (v.vanishesAt_iff.mpr (Or.inr hv))⟩

end AlgebraicCurve.Place
