/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFieldSections
public import Nyll.AlgebraicCurves.Differentials.Local.Order

/-! # The additive Čech equation in terms of principal parts -/

public section

open AlgebraicGeometry CategoryTheory NeronModelInfra
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicCurve.CurveModel

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] (M : CurveModel K F)
  (V : M.C.TwoAffineOpenCover)

local notation "A" => V.cover M.toBase

variable [Nonempty V.U0] [Nonempty V.U1] [Nonempty (V.U0 ⊓ V.U1 : M.C.Opens)]

/-- The boundary equation is equivalent to a global rational function
regular on the first chart and congruent to z on the second. -/
theorem chart_boundary_iff (z : (A).A01) :
    (∃ a b, (A).ρ1 b - (A).ρ0 a = z) ↔
    ∃ r : F,
      (∀ R, (M.placeEquiv.symm R).val ∈ V.U0 → r ∈ R.toValuationSubring) ∧
      ∀ R, (M.placeEquiv.symm R).val ∈ V.U1 →
        r - M.chartRead (V.U0 ⊓ V.U1) z ∈ R.toValuationSubring := by
  let read := M.chartRead (V.U0 ⊓ V.U1)
  have e0 (a : (A).A0) : read ((A).ρ0 a) = M.chartRead V.U0 a :=
    M.chartRead_restrict (V := V.U0 ⊓ V.U1) (U := V.U0) inf_le_left a
  have e1 (b : (A).A1) : read ((A).ρ1 b) = M.chartRead V.U1 b :=
    M.chartRead_restrict (V := V.U0 ⊓ V.U1) (U := V.U1) inf_le_right b
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨-M.chartRead V.U0 a, fun R h =>
      neg_mem (M.chartRead_mem V.U0 a R h), fun R h => ?_⟩
    change -M.chartRead V.U0 a - read _ ∈ _
    erw [map_sub, e1, e0, show ∀ x y : F, -x - (y - x) = -y from
      fun x y => by rw [sub_eq_add_neg, neg_sub, ← add_sub_assoc, neg_add_cancel, zero_sub]]
    exact neg_mem (M.chartRead_mem V.U1 b R h)
  · rintro ⟨r, hr, hs⟩
    obtain ⟨a, ha⟩ := M.exists_chartRead V.U0 r hr
    obtain ⟨b, hb⟩ := M.exists_chartRead V.U1 (r - read z) hs
    refine ⟨-a, -b, M.chartRead_injective (V.U0 ⊓ V.U1) ?_⟩
    change read _ = read z
    erw [map_sub, e1, e0, map_neg, map_neg, ha, hb, neg_sub, sub_neg_eq_add, sub_add_cancel]

/-- Prescribed Laurent coefficients enter precisely through the overlap equation. -/
theorem chart_boundary_iff_principal_parts (z : (A).A01) (u : Place K F →₀ K)
    (h0 : ∀ R, (M.placeEquiv.symm R).val ∈ V.U0 → u R = 0)
    (h1 : ∀ R, (M.placeEquiv.symm R).val ∈ V.U1 →
      M.chartRead (V.U0 ⊓ V.U1) z - algebraMap K F (u R) / R.uniformizer ∈ R.toValuationSubring) :
    (∃ a b, (A).ρ1 b - (A).ρ0 a = z) ↔
      ∃ r : F, ∀ R : Place K F,
        r - algebraMap K F (u R) / R.uniformizer ∈ R.toValuationSubring := by
  rw [M.chart_boundary_iff V]
  refine exists_congr fun r => ?_
  constructor
  · rintro ⟨hr, hs⟩ R
    have hex : (M.placeEquiv.symm R).val ∈ V.U0 ⊔ V.U1 := by rw [V.sup_eq_top]; trivial
    rcases hex with h | h
    · rw [h0 R h, map_zero, zero_div, sub_zero]
      exact hr R h
    · have he := add_mem (hs R h) (h1 R h)
      rw [sub_add_sub_cancel] at he
      exact he
  · intro h
    constructor
    · intro R hr
      have he := h R
      rw [h0 R hr, map_zero, zero_div, sub_zero] at he
      exact he
    · intro R hr
      have he := sub_mem (h R) (h1 R hr)
      rw [sub_sub_sub_cancel_right] at he
      exact he

end AlgebraicCurve.CurveModel
