/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.EllipticCoprimeDegreePointSurjectivity
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.EllipticCoprimeDegreePointKernels

/-! # Naturality of the elliptic maps for the actual coefficient actions -/

public section

noncomputable section

namespace AnabelianGeometry.PuncturedElliptic

open WeierstrassCurve.Affine

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {b : K}

private theorem sourceCurve_baseChange_eq (b : K) :
    (sourceCurve b).baseChange L = sourceCurve (algebraMap K L b) := by
  ext <;> simp only [sourceCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    map_zero, map_one, map_mul, map_sub, map_ofNat]

private theorem targetCurve_baseChange_eq (b : K) :
    (targetCurve b).baseChange L = targetCurve (algebraMap K L b) := by
  ext <;> simp only [targetCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    map_zero, map_one, map_mul, map_sub, map_neg, map_ofNat]

variable [DecidableEq L]

private def pointEquivOfCurveEq {W W' : WeierstrassCurve.Affine L} (h : W = W') :
    W.Point ≃+ W'.Point := by
  subst W'
  exact AddEquiv.refl _

private theorem pointEquivOfCurveEq_some {W W' : WeierstrassCurve.Affine L} (h : W = W')
    {x y : L} (p : W.Nonsingular x y) :
    pointEquivOfCurveEq h (.some x y p) = .some x y (h ▸ p) := by
  subst W'
  rfl

variable [CharZero L] (hb : b ^ 2 - 18 * b + 9 = 0)

include hb in
omit [CharZero L] [DecidableEq L] in
private theorem parameter_relation_map :
    (algebraMap K L b) ^ 2 - 18 * (algebraMap K L b) + 9 = 0 := by
  simpa only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_zero] using
    congrArg (algebraMap K L) hb

omit [CharZero L] [DecidableEq L] in
private theorem scale_relation_map {e : K} (he : e ^ 2 = -6) :
    (algebraMap K L e) ^ 2 = -6 := by
  simpa only [map_pow, map_neg, map_ofNat] using congrArg (algebraMap K L) he

include hb in
/-- The degree-two point map on the literal Weierstrass base changes. -/
def degreeTwoPointMap_baseChange : ((sourceCurve b).baseChange L).toAffine.Point →
    ((targetCurve b).baseChange L).toAffine.Point :=
  fun P => (pointEquivOfCurveEq (targetCurve_baseChange_eq b (L := L))).symm
    (degreeTwoPointMap (parameter_relation_map hb)
      (pointEquivOfCurveEq (sourceCurve_baseChange_eq b (L := L)) P))

include hb in
/-- The degree-three point map on the literal Weierstrass base changes. -/
def degreeThreePointMap_baseChange {e : K} (he : e ^ 2 = -6) :
    ((sourceCurve b).baseChange L).toAffine.Point → ((targetCurve b).baseChange L).toAffine.Point :=
  fun P => (pointEquivOfCurveEq (targetCurve_baseChange_eq b (L := L))).symm
    (degreeThreePointMap (parameter_relation_map hb) (scale_relation_map he)
      (pointEquivOfCurveEq (sourceCurve_baseChange_eq b (L := L)) P))

omit [CharZero L] in
private theorem pointEquivOfCurveEq_symm_some {W W' : WeierstrassCurve.Affine L} (h : W = W')
    {x y : L} (p : W'.Nonsingular x y) :
    (pointEquivOfCurveEq h).symm (.some x y p) = .some x y (h.symm ▸ p) := by
  subst W'
  rfl

omit [DecidableEq L] in
private theorem degreeTwoX_map (σ : L ≃ₐ[K] L) (x : L) :
    degreeTwoX (algebraMap K L b) (σ x) = σ (degreeTwoX (algebraMap K L b) x) := by
  simp only [degreeTwoX, map_div₀, map_add, map_mul, map_sub, map_pow, map_ofNat, map_one,
    AlgEquiv.commutes]

omit [CharZero L] [DecidableEq L] in
private theorem degreeTwoY_map (σ : L ≃ₐ[K] L) (x y : L) :
    degreeTwoY (algebraMap K L b) (σ x) (σ y) = σ (degreeTwoY (algebraMap K L b) x y) := by
  simp only [degreeTwoY, map_mul, map_div₀, map_sub, map_pow, AlgEquiv.commutes]

omit [DecidableEq L] in
private theorem degreeThreeX_map (σ : L ≃ₐ[K] L) (x : L) :
    degreeThreeX (algebraMap K L b) (σ x) = σ (degreeThreeX (algebraMap K L b) x) := by
  simp only [degreeThreeX, degreeThreeQuotientX, map_neg, map_div₀, map_add, map_mul, map_sub,
    map_pow, map_ofNat, map_one, AlgEquiv.commutes]

omit [CharZero L] [DecidableEq L] in
private theorem degreeThreeY_map (σ : L ≃ₐ[K] L) (e : K) (x y : L) :
    degreeThreeY (algebraMap K L b) (algebraMap K L e) (σ x) (σ y) =
      σ (degreeThreeY (algebraMap K L b) (algebraMap K L e) x y) := by
  simp only [degreeThreeY, degreeThreeQuotientY, map_div₀, map_mul, map_sub, map_pow,
    map_ofNat, map_one, AlgEquiv.commutes]

/-- The degree-two point map commutes with the coefficient automorphism. -/
theorem degreeTwoPointMap_baseChange_commutes (σ : L ≃ₐ[K] L)
    (P : ((sourceCurve b).baseChange L).toAffine.Point) :
    degreeTwoPointMap_baseChange hb (Point.map σ.toAlgHom P) =
      Point.map σ.toAlgHom (degreeTwoPointMap_baseChange hb P) := by
  cases P with
  | zero =>
    change degreeTwoPointMap_baseChange hb (Point.map σ.toAlgHom 0) =
      Point.map σ.toAlgHom (degreeTwoPointMap_baseChange hb 0)
    rw [map_zero]
    simp only [degreeTwoPointMap_baseChange, map_zero]
    change (pointEquivOfCurveEq (targetCurve_baseChange_eq b (L := L))).symm 0 =
      Point.map σ.toAlgHom ((pointEquivOfCurveEq (targetCurve_baseChange_eq b (L := L))).symm 0)
    simp only [map_zero]
  | some x y h =>
    have hPole : σ x = 0 ↔ x = 0 := map_eq_zero_iff σ σ.injective
    by_cases hx : x = 0
    · have hσx : σ.toAlgHom x = 0 := hPole.mpr hx
      simp only [Point.map_some, degreeTwoPointMap_baseChange, pointEquivOfCurveEq_some,
        degreeTwoPointMap, dite_eq_left hx, dite_eq_left hσx]
      simp only [← Point.zero_def, map_zero]
    · simp only [Point.map_some, degreeTwoPointMap_baseChange, pointEquivOfCurveEq_some,
        degreeTwoPointMap, dite_eq_right hx, dite_eq_right (fun h => hx (hPole.mp h)),
        pointEquivOfCurveEq_symm_some, Point.some.injEq, AlgEquiv.coe_toAlgHom]
      exact ⟨degreeTwoX_map σ x, degreeTwoY_map σ x y⟩

/-- The degree-three point map commutes with the coefficient automorphism. -/
theorem degreeThreePointMap_baseChange_commutes {e : K} (he : e ^ 2 = -6) (σ : L ≃ₐ[K] L)
    (P : ((sourceCurve b).baseChange L).toAffine.Point) :
    degreeThreePointMap_baseChange hb he (Point.map σ.toAlgHom P) =
      Point.map σ.toAlgHom (degreeThreePointMap_baseChange hb he P) := by
  cases P with
  | zero =>
    change degreeThreePointMap_baseChange hb he (Point.map σ.toAlgHom 0) =
      Point.map σ.toAlgHom (degreeThreePointMap_baseChange hb he 0)
    rw [map_zero]
    simp only [degreeThreePointMap_baseChange, map_zero]
    change (pointEquivOfCurveEq (targetCurve_baseChange_eq b (L := L))).symm 0 =
      Point.map σ.toAlgHom ((pointEquivOfCurveEq (targetCurve_baseChange_eq b (L := L))).symm 0)
    simp only [map_zero]
  | some x y h =>
    have hPole : σ x = 1 ↔ x = 1 := map_eq_one_iff σ σ.injective
    by_cases hx : x = 1
    · have hσx : σ.toAlgHom x = 1 := hPole.mpr hx
      simp only [Point.map_some, degreeThreePointMap_baseChange, pointEquivOfCurveEq_some,
        degreeThreePointMap, dite_eq_left hx, dite_eq_left hσx]
      simp only [← Point.zero_def, map_zero]
    · simp only [Point.map_some, degreeThreePointMap_baseChange, pointEquivOfCurveEq_some,
        degreeThreePointMap, dite_eq_right hx, dite_eq_right (fun h => hx (hPole.mp h)),
        pointEquivOfCurveEq_symm_some, Point.some.injEq, AlgEquiv.coe_toAlgHom]
      exact ⟨degreeThreeX_map σ x, degreeThreeY_map σ e x y⟩

/-- Surjectivity on the actual Weierstrass base change for the degree-two map. -/
theorem degreeTwoPointMap_baseChange_surjective [IsAlgClosed L] :
    Function.Surjective (degreeTwoPointMap_baseChange hb (L := L)) := by
  exact (pointEquivOfCurveEq (targetCurve_baseChange_eq b (L := L))).symm.surjective.comp
    ((degreeTwoPointMap_surjective (parameter_relation_map hb)).comp
      (pointEquivOfCurveEq (sourceCurve_baseChange_eq b (L := L))).surjective)

/-- Surjectivity on the actual Weierstrass base change for the degree-three map. -/
theorem degreeThreePointMap_baseChange_surjective [IsAlgClosed L] {e : K} (he : e ^ 2 = -6) :
    Function.Surjective (degreeThreePointMap_baseChange hb he (L := L)) := by
  exact (pointEquivOfCurveEq (targetCurve_baseChange_eq b (L := L))).symm.surjective.comp
    ((degreeThreePointMap_surjective (parameter_relation_map hb) (scale_relation_map he)).comp
      (pointEquivOfCurveEq (sourceCurve_baseChange_eq b (L := L))).surjective)

/-- The literal base-changed degree-two map has its fibre above zero killed by two. -/
theorem degreeTwoPointMap_baseChange_two_nsmul_eq_zero
    (P : ((sourceCurve b).baseChange L).toAffine.Point)
    (hP : degreeTwoPointMap_baseChange hb P = 0) : 2 • P = 0 := by
  let S := pointEquivOfCurveEq (sourceCurve_baseChange_eq b (L := L))
  let T := pointEquivOfCurveEq (targetCurve_baseChange_eq b (L := L))
  have hzero : degreeTwoPointMap (parameter_relation_map hb) (S P) = 0 := by
    apply T.symm.injective
    rw [map_zero]
    exact hP
  apply S.injective
  rw [map_nsmul, map_zero]
  exact degreeTwoPointMap_two_nsmul_eq_zero (parameter_relation_map hb) (S P) hzero

/-- The literal base-changed degree-three map has its fibre above zero killed by three. -/
theorem degreeThreePointMap_baseChange_three_nsmul_eq_zero {e : K} (he : e ^ 2 = -6)
    (P : ((sourceCurve b).baseChange L).toAffine.Point)
    (hP : degreeThreePointMap_baseChange hb he P = 0) : 3 • P = 0 := by
  let S := pointEquivOfCurveEq (sourceCurve_baseChange_eq b (L := L))
  let T := pointEquivOfCurveEq (targetCurve_baseChange_eq b (L := L))
  have hzero :
      degreeThreePointMap (parameter_relation_map hb) (scale_relation_map he) (S P) = 0 := by
    apply T.symm.injective
    rw [map_zero]
    exact hP
  apply S.injective
  rw [map_nsmul, map_zero]
  exact degreeThreePointMap_three_nsmul_eq_zero
    (parameter_relation_map hb) (scale_relation_map he) (S P) hzero

end AnabelianGeometry.PuncturedElliptic
