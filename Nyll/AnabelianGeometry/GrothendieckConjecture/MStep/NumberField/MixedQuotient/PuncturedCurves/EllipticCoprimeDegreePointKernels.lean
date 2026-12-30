/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.EllipticCoprimeDegreeMaps

/-! # The fibres above infinity for the two explicit elliptic maps -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.PuncturedElliptic

open WeierstrassCurve.Affine

variable {K : Type*} [Field K] [CharZero K] {b : K} (hb : b ^ 2 - 18 * b + 9 = 0)

include hb in
/-- The affine fibre of infinity for the degree-two map is exactly its pole. -/
theorem degreeTwoPointMap_some_eq_zero_iff {x y : K}
    (h : (sourceCurve b).toAffine.Nonsingular x y) :
    degreeTwoPointMap hb (.some x y h) = 0 ↔ x = 0 := by
  by_cases hx : x = 0
  · rw [degreeTwoPointMap, dite_eq_left hx, Point.zero_def]
    exact ⟨fun _ => hx, fun _ => rfl⟩
  · rw [degreeTwoPointMap, dite_eq_right hx]
    exact ⟨fun h0 => (Point.some_ne_zero _ h0).elim, fun h0 => (hx h0).elim⟩

include hb in
/-- The affine fibre of infinity for the degree-three map is exactly its pole. -/
theorem degreeThreePointMap_some_eq_zero_iff {e : K} (he : e ^ 2 = -6) {x y : K}
    (h : (sourceCurve b).toAffine.Nonsingular x y) :
    degreeThreePointMap hb he (.some x y h) = 0 ↔ x = 1 := by
  by_cases hx : x = 1
  · rw [degreeThreePointMap, dite_eq_left hx, Point.zero_def]
    exact ⟨fun _ => hx, fun _ => rfl⟩
  · rw [degreeThreePointMap, dite_eq_right hx]
    exact ⟨fun h0 => (Point.some_ne_zero _ h0).elim, fun h0 => (hx h0).elim⟩

include hb in
/-- The points mapping to infinity by the degree-two formula are killed by two. -/
theorem degreeTwoPointMap_two_nsmul_eq_zero [DecidableEq K] (P : (sourceCurve b).toAffine.Point)
    (hP : degreeTwoPointMap hb P = 0) : 2 • P = 0 := by
  cases P with
  | zero => exact nsmul_zero 2
  | some x y h =>
    obtain rfl := (degreeTwoPointMap_some_eq_zero_iff hb h).mp hP
    have hY := h.left
    rw [equation_iff] at hY
    have hy : y = 0 := by
      have hs : y ^ 2 = 0 := by
        simpa [sourceCurve, WeierstrassCurve.toAffine] using hY
      exact sq_eq_zero_iff.mp hs
    subst y
    rw [two_nsmul]
    apply Point.add_self_of_Y_eq
    simp only [negY, sourceCurve, WeierstrassCurve.toAffine, zero_mul, sub_zero, neg_zero]

include hb in
private theorem fourParameter_sub_two_ne_zero : 4 * b - 2 ≠ 0 := by
  intro h
  have he : b = 1 / 2 := by linear_combination h / 4
  norm_num [he] at hb

include hb in
private theorem sourceCurve_point_at_one_add_self [DecidableEq K] {y : K}
    (h : (sourceCurve b).toAffine.Nonsingular 1 y) :
    let P : (sourceCurve b).toAffine.Point := .some 1 y h
    P + P = -P := by
  intro P
  let W := (sourceCurve b).toAffine
  have hY := h.left
  rw [equation_iff] at hY
  have hY' : y ^ 2 = 4 * b - 2 := by
    simp only [sourceCurve, WeierstrassCurve.toAffine, zero_mul, add_zero, one_pow, mul_one] at hY
    linear_combination hY
  have hy : y ≠ 0 := by
    rintro rfl
    exact fourParameter_sub_two_ne_zero hb (by simpa using hY'.symm)
  have hNeg : W.negY 1 y = -y := by
    simp only [W, negY, sourceCurve, zero_mul, sub_zero]
  have hNo : y ≠ W.negY 1 y := by
    rw [hNeg]
    intro hOpp
    apply hy
    linear_combination hOpp / 2
  let ℓ := W.slope 1 1 y y
  have hSlope : ℓ = (7 * b - 3) / (2 * y) := by
    dsimp only [ℓ]
    rw [slope_of_Y_ne rfl hNo, hNeg]
    simp only [W, sourceCurve, zero_mul, one_pow, mul_one, sub_zero]
    congr 1 <;> ring
  have hSlopeSq : ℓ ^ 2 = 3 * b := by
    rw [hSlope, div_pow, div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) hy))]
    linear_combination hb - 12 * b * hY'
  have hx : W.addX 1 1 ℓ = 1 := by
    rw [addX, hSlopeSq]
    simp only [W, sourceCurve, zero_mul, add_zero]
    ring
  change Point.some 1 y h + Point.some 1 y h = -Point.some 1 y h
  rw [Point.add_self_of_Y_ne hNo, Point.neg_some, Point.some.injEq]
  refine ⟨hx, ?_⟩
  change W.addY 1 1 y ℓ = W.negY 1 y
  rw [addY, negAddY, hx, sub_self, mul_zero, zero_add]

include hb in
/-- The points mapping to infinity by the degree-three formula are killed by three. -/
theorem degreeThreePointMap_three_nsmul_eq_zero [DecidableEq K] {e : K} (he : e ^ 2 = -6)
    (P : (sourceCurve b).toAffine.Point) (hP : degreeThreePointMap hb he P = 0) : 3 • P = 0 := by
  cases P with
  | zero => exact nsmul_zero 3
  | some x y h =>
    obtain rfl := (degreeThreePointMap_some_eq_zero_iff hb he h).mp hP
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul,
      sourceCurve_point_at_one_add_self hb h, neg_add_cancel]

end AnabelianGeometry.PuncturedElliptic
