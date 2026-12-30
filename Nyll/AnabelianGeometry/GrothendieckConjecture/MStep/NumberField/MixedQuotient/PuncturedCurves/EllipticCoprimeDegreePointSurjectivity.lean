/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.EllipticCoprimeDegreeMaps

/-! # Geometric surjectivity for the two explicit elliptic point maps -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.PuncturedElliptic

open Polynomial WeierstrassCurve.Affine

variable {K : Type*} [Field K] [CharZero K] {b : K} (hb : b ^ 2 - 18 * b + 9 = 0)

include hb in
private theorem degreeTwoX_has_fibre [IsAlgClosed K] (w : K) :
    ∃ x, x ≠ 0 ∧ degreeTwoX b x = w := by
  let p : K[X] := X ^ 2 + C (3 * (b - 1) - w) * X + C b
  have hD : p.natDegree = 2 := by
    dsimp only [p]
    rw [natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt]
    · simp only [natDegree_X_pow]
    · have h : (C (3 * (b - 1) - w) * X : K[X]).natDegree ≤
          (C (3 * (b - 1) - w)).natDegree + (X : K[X]).natDegree := natDegree_mul_le
      simp only [natDegree_C, natDegree_X, zero_add, natDegree_X_pow] at h ⊢
      omega
  obtain ⟨x, h⟩ := IsAlgClosed.exists_root p
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [hD]; decide)))
  have hEq : x ^ 2 + (3 * (b - 1) - w) * x + b = 0 := by
    simpa only [IsRoot.def, p, eval_add, eval_mul, eval_pow, eval_X, eval_C] using h
  have hx : x ≠ 0 := by
    rintro rfl
    exact parameter_ne_zero hb (by simpa using hEq)
  refine ⟨x, hx, ?_⟩
  rw [degreeTwoX, div_eq_iff hx]
  linear_combination hEq

include hb in
private theorem cubicPoleCoeff_ne_zero : 16 * b - 8 ≠ 0 := by
  intro h
  have he : b = 1 / 2 := by linear_combination h / 16
  norm_num [he] at hb

include hb in
private theorem degreeThreeX_has_fibre [IsAlgClosed K] (w : K) :
    ∃ x, x ≠ 1 ∧ degreeThreeX b x = w := by
  let v := (-3 / 2) * (w - 4 * (b - 1) / 3)
  let p : K[X] := X ^ 3 + (C (1 - v) * X ^ 2 + C (14 * b - 6) * X) + C (16 * b - 8)
  have hD : p.natDegree = 3 := by
    dsimp only [p]
    rw [natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt]
    · simp only [natDegree_X_pow]
    · let q : K[X] := C (1 - v) * X ^ 2
      let r : K[X] := C (14 * b - 6) * X
      have h : (q + r).natDegree ≤ max q.natDegree r.natDegree := natDegree_add_le _ _
      have h₂ : q.natDegree ≤ (C (1 - v)).natDegree + (X ^ 2 : K[X]).natDegree := natDegree_mul_le
      have h₁ : r.natDegree ≤ (C (14 * b - 6)).natDegree + (X : K[X]).natDegree := natDegree_mul_le
      simp only [natDegree_C, natDegree_X, natDegree_X_pow, zero_add] at h₂ h₁ ⊢
      exact lt_of_le_of_lt (h.trans (max_le h₂ (h₁.trans (by decide)))) (by decide)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [hD]; decide)))
  have hEq : z ^ 3 + ((1 - v) * z ^ 2 + (14 * b - 6) * z) + (16 * b - 8) = 0 := by
    simpa only [IsRoot.def, p, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hz
  have hz₀ : z ≠ 0 := by
    rintro rfl
    exact cubicPoleCoeff_ne_zero hb (by simpa using hEq)
  have hx : z + 1 ≠ 1 := by simpa using hz₀
  have hQuot : degreeThreeQuotientX b (z + 1) = v := by
    rw [degreeThreeQuotientX, add_sub_cancel_right, div_eq_iff (pow_ne_zero _ hz₀)]
    linear_combination hEq
  refine ⟨z + 1, hx, ?_⟩
  rw [degreeThreeX, hQuot]
  dsimp only [v]
  ring

include hb in
private theorem exists_affinePoint_of_X [IsAlgClosed K] (x : K) :
    ∃ y, (sourceCurve b).toAffine.Nonsingular x y := by
  let : (sourceCurve b).IsElliptic := sourceCurve_isElliptic hb
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq
    (x ^ 3 + 3 * (b - 1) * x ^ 2 + b * x) (n := 2) (by decide)
  refine ⟨y, equation_iff_nonsingular.mp ?_⟩
  rw [equation_iff]
  simpa only [sourceCurve, WeierstrassCurve.toAffine, zero_mul, add_zero] using hy

omit [CharZero K] in
private theorem negY_source (x y : K) : (sourceCurve b).toAffine.negY x y = -y := by
  simp only [negY, sourceCurve, WeierstrassCurve.toAffine, zero_mul, sub_zero]

omit [CharZero K] in
private theorem negY_target (x y : K) : (targetCurve b).toAffine.negY x y = -y := by
  simp only [negY, targetCurve, WeierstrassCurve.toAffine, zero_mul, sub_zero]

include hb in
/-- The degree-two formula commutes with inversion on the elliptic points. -/
theorem degreeTwoPointMap_neg (P : (sourceCurve b).toAffine.Point) :
    degreeTwoPointMap hb (-P) = -(degreeTwoPointMap hb P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · simp only [Point.neg_some, degreeTwoPointMap, dite_eq_left hx]
      rfl
    · simp only [Point.neg_some, degreeTwoPointMap, dite_eq_right hx, Point.some.injEq, true_and]
      rw [negY_source, negY_target, degreeTwoY, degreeTwoY, neg_mul]

include hb in
/-- The degree-three formula commutes with inversion on the elliptic points. -/
theorem degreeThreePointMap_neg {e : K} (he : e ^ 2 = -6)
    (P : (sourceCurve b).toAffine.Point) :
    degreeThreePointMap hb he (-P) = -(degreeThreePointMap hb he P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 1
    · simp only [Point.neg_some, degreeThreePointMap, dite_eq_left hx]
      rfl
    · simp only [Point.neg_some, degreeThreePointMap, dite_eq_right hx, Point.some.injEq, true_and]
      rw [negY_source, negY_target]
      simp only [degreeThreeY, degreeThreeQuotientY, neg_mul, mul_neg]

omit [CharZero K] in
private theorem surjective_of_affine_x_fibres {S T : WeierstrassCurve.Affine K}
    (f : S.Point → T.Point) (h0 : f 0 = 0) (hn : ∀ P : S.Point, f (-P) = -f P)
    (hX : ∀ u, ∃ (P : S.Point) (v : K) (h : T.Nonsingular u v), f P = .some u v h) :
    Function.Surjective f := by
  intro P
  cases P with
  | zero => exact ⟨0, h0⟩
  | some u v h =>
    obtain ⟨Q, w, hw, hQ⟩ := hX u
    rcases (Point.X_eq_iff (h₁ := hw) (h₂ := h)).mp rfl with hq | hq
    · exact ⟨Q, hQ.trans hq⟩
    · exact ⟨-Q, (hn Q).trans (by rw [hQ, hq, neg_neg])⟩

include hb in
/-- Every geometric point of the common target lifts along the degree-two map. -/
theorem degreeTwoPointMap_surjective [IsAlgClosed K] :
    Function.Surjective (degreeTwoPointMap hb) := by
  apply surjective_of_affine_x_fibres _ rfl (degreeTwoPointMap_neg hb)
  intro u
  obtain ⟨x, hx, rfl⟩ := degreeTwoX_has_fibre hb u
  obtain ⟨y, hy⟩ := exists_affinePoint_of_X hb x
  let : (targetCurve b).IsElliptic := targetCurve_isElliptic hb
  have hv : (targetCurve b).toAffine.Nonsingular (degreeTwoX b x) (degreeTwoY b x y) :=
    equation_iff_nonsingular.mp (degreeTwo_equation hb hx hy.left)
  have hMap : degreeTwoPointMap hb (.some x y hy) = .some _ _ hv := by
    simp only [degreeTwoPointMap, dite_eq_right hx]
  exact ⟨.some x y hy, degreeTwoY b x y, hv, hMap⟩

include hb in
/-- Every geometric point of the common target lifts along the degree-three map. -/
theorem degreeThreePointMap_surjective [IsAlgClosed K] {e : K} (he : e ^ 2 = -6) :
    Function.Surjective (degreeThreePointMap hb he) := by
  apply surjective_of_affine_x_fibres _ rfl (degreeThreePointMap_neg hb he)
  intro u
  obtain ⟨x, hx, rfl⟩ := degreeThreeX_has_fibre hb u
  obtain ⟨y, hy⟩ := exists_affinePoint_of_X hb x
  let : (targetCurve b).IsElliptic := targetCurve_isElliptic hb
  have hv : (targetCurve b).toAffine.Nonsingular (degreeThreeX b x) (degreeThreeY b e x y) :=
    equation_iff_nonsingular.mp (degreeThree_equation hb he hx hy.left)
  have hMap : degreeThreePointMap hb he (.some x y hy) = .some _ _ hv := by
    simp only [degreeThreePointMap, dite_eq_right hx]
  exact ⟨.some x y hy, degreeThreeY b e x y, hv, hMap⟩

end AnabelianGeometry.PuncturedElliptic
