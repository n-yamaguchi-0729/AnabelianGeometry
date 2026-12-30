/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.EllipticCoprimeDegreeEquations

/-! # The affine formulas for the two elliptic maps -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.PuncturedElliptic

open WeierstrassCurve.Affine

variable {K : Type*} [Field K]

/-- The horizontal coordinate of the degree-two Vélu map. -/
def degreeTwoX (b x : K) : K := (x ^ 2 + 3 * (b - 1) * x + b) / x

/-- The vertical coordinate of the degree-two Vélu map. -/
def degreeTwoY (b x y : K) : K := y * ((x ^ 2 - b) / x ^ 2)

/-- The horizontal coordinate of the degree-three map to its quotient equation. -/
def degreeThreeQuotientX (b x : K) : K :=
  (x * (x - 1) ^ 2 + (14 * b - 6) * (x - 1) + (16 * b - 8)) / (x - 1) ^ 2

/-- The vertical coordinate of the degree-three map to its quotient equation. -/
def degreeThreeQuotientY (b x y : K) : K :=
  y * (((x - 1) ^ 3 - (14 * b - 6) * (x - 1) - 2 * (16 * b - 8)) / (x - 1) ^ 3)

/-- The horizontal coordinate of the degree-three map to the common target. -/
def degreeThreeX (b x : K) : K :=
  (-2 / 3) * degreeThreeQuotientX b x + 4 * (b - 1) / 3

/-- The vertical coordinate of the degree-three map to the common target. -/
def degreeThreeY (b e x y : K) : K := (e / 3) ^ 3 * degreeThreeQuotientY b x y

variable [CharZero K] {b : K} (hb : b ^ 2 - 18 * b + 9 = 0)

include hb

omit [CharZero K] in
/-- The degree-two formulas send a point of the source equation to the target. -/
theorem degreeTwo_equation {x y : K} (hx : x ≠ 0) (h : (sourceCurve b).toAffine.Equation x y) :
    (targetCurve b).toAffine.Equation (degreeTwoX b x) (degreeTwoY b x y) := by
  rw [equation_iff] at h ⊢
  simp only [sourceCurve, targetCurve, WeierstrassCurve.toAffine, zero_mul, add_zero] at h ⊢
  rw [degreeTwoY, mul_pow, h]
  unfold degreeTwoX
  field_simp [hx]
  linear_combination 9 * x ^ 2 * (3 * b * x + b + x ^ 2 - 3 * x) * hb

omit [CharZero K] in
/-- The degree-three quotient formulas preserve the intermediate cubic equation. -/
theorem degreeThreeQuotient_equation {x y : K}
    (hx : x ≠ 1) (h : (sourceCurve b).toAffine.Equation x y) :
    (cubicQuotientCurve b).toAffine.Equation (degreeThreeQuotientX b x)
      (degreeThreeQuotientY b x y) := by
  rw [equation_iff] at h ⊢
  simp only [sourceCurve, cubicQuotientCurve, WeierstrassCurve.toAffine,
    zero_mul, add_zero] at h ⊢
  rw [degreeThreeQuotientY, mul_pow, h]
  unfold degreeThreeQuotientX
  field_simp [sub_ne_zero.mpr hx]
  linear_combination -2 * (x - 1) ^ 2 *
    (14 * b * x + 10 * b + 84 * x ^ 4 - 339 * x ^ 3 + 513 * x ^ 2 - 351 * x + 81) * hb

/-- Scaling the intermediate equation maps it to the same elliptic target
as the degree-two formula. -/
theorem degreeThreeTarget_equation {e x y : K} (he : e ^ 2 = -6)
    (h : (cubicQuotientCurve b).toAffine.Equation x y) :
    (targetCurve b).toAffine.Equation ((-2 / 3) * x + 4 * (b - 1) / 3) ((e / 3) ^ 3 * y) := by
  rw [equation_iff] at h ⊢
  simp only [cubicQuotientCurve, targetCurve, WeierstrassCurve.toAffine,
    zero_mul, add_zero] at h ⊢
  have he₂ : (e / 3) ^ 2 = -2 / 3 := by linear_combination he / 9
  have he₆ : ((e / 3) ^ 3) ^ 2 = (-2 / 3) ^ 3 := by
    rw [← he₂]
    ring
  rw [mul_pow, h, he₆]
  linear_combination -(16 / 27) * (-14 * b + 12 * x + 105) * hb

/-- The degree-three formulas send a point of the source equation to the
same target as the degree-two formulas. -/
theorem degreeThree_equation {e x y : K} (he : e ^ 2 = -6)
    (hx : x ≠ 1) (h : (sourceCurve b).toAffine.Equation x y) :
    (targetCurve b).toAffine.Equation (degreeThreeX b x) (degreeThreeY b e x y) :=
  degreeThreeTarget_equation hb he (degreeThreeQuotient_equation hb hx h)

/-- The degree-two affine formulas extend to a map on all Weierstrass points,
sending their denominator locus to the point at infinity. -/
noncomputable def degreeTwoPointMap :
    (sourceCurve b).toAffine.Point → (targetCurve b).toAffine.Point
  | .zero => .zero
  | .some x y h => by
    classical
    let : (targetCurve b).IsElliptic := targetCurve_isElliptic hb
    exact if hx : x = 0 then .zero else
      .some _ _ (equation_iff_nonsingular.mp (degreeTwo_equation hb hx h.left))

/-- The degree-three affine formulas extend to a map on all Weierstrass points,
sending their denominator locus to the point at infinity. -/
noncomputable def degreeThreePointMap {e : K} (he : e ^ 2 = -6) :
    (sourceCurve b).toAffine.Point → (targetCurve b).toAffine.Point
  | .zero => .zero
  | .some x y h => by
    classical
    let : (targetCurve b).IsElliptic := targetCurve_isElliptic hb
    exact if hx : x = 1 then .zero else
      .some _ _ (equation_iff_nonsingular.mp (degreeThree_equation hb he hx h.left))

end AnabelianGeometry.PuncturedElliptic
