/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! # Intrinsic dimensions of principal quotients of a Weierstrass coordinate ring -/

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

/-- The horizontal coordinate in the affine coordinate ring. -/
def coordinateX : W.CoordinateRing := algebraMap K[X] W.CoordinateRing X

/-- The vertical coordinate in the affine coordinate ring. -/
def coordinateY : W.CoordinateRing := CoordinateRing.mk W Y

/-- The length of a principal quotient as a vector space over the base field. -/
def coordinateLength (z : W.CoordinateRing) : ℕ :=
  Module.finrank K (W.CoordinateRing ⧸ Ideal.span {z})

/-- The principal quotient dimension is invariant under a coefficient-linear
isomorphism of the coordinate rings. -/
theorem coordinateLength_map {W' : WeierstrassCurve.Affine K}
    (e : W.CoordinateRing ≃ₐ[K] W'.CoordinateRing) (z : W.CoordinateRing) :
    W'.coordinateLength (e z) = W.coordinateLength z := by
  let I : Ideal W.CoordinateRing := Ideal.span {z}
  let J : Ideal W'.CoordinateRing := Ideal.span {e z}
  have hIJ : J = I.map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  exact (Ideal.quotientEquivAlg I J e hIJ).toLinearEquiv.finrank_eq.symm

private theorem coefficientMap_C (a : K) :
    algebraMap K[X] W.CoordinateRing (C a) = algebraMap K W.CoordinateRing a :=
  (IsScalarTower.algebraMap_apply K K[X] W.CoordinateRing a).symm

open Classical in
private theorem coordinateLength_smul_basis (p q : K[X])
    (hz : p • (1 : W.CoordinateRing) + q • W.coordinateY ≠ 0) :
    W.coordinateLength (p • 1 + q • W.coordinateY) =
      max (2 * p.natDegree) (if q = 0 then 0 else 2 * q.natDegree + 3) := by
  classical
  rw [coordinateLength, finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hz,
    natDegree, coordinateY, CoordinateRing.degree_norm_smul_basis]
  by_cases hq : q = 0
  · have hp : p ≠ 0 := by
      intro h
      exact hz (by rw [h, hq, zero_smul, zero_smul, zero_add])
    rw [ite_eq_left hq]
    simp only [hq, degree_zero, two_nsmul, WithBot.bot_add, max_bot_right,
      Polynomial.degree_eq_natDegree hp, Nat.max_zero, two_mul]
    exact WithBot.unbotD_coe _ _
  · by_cases hp : p = 0
    · simp only [hp, degree_zero, natDegree_zero, mul_zero, ite_eq_right hq, two_nsmul,
        WithBot.bot_add, max_bot_left, Polynomial.degree_eq_natDegree hq, Nat.zero_max, two_mul]
      exact WithBot.unbotD_coe _ _
    · simp only [ite_eq_right hq, two_nsmul, Polynomial.degree_eq_natDegree hp,
        Polynomial.degree_eq_natDegree hq, two_mul]
      exact WithBot.unbotD_coe _ _

/-- The horizontal coordinate is nonzero. -/
theorem coordinateX_ne_zero : W.coordinateX ≠ 0 := by
  intro h
  apply (X_ne_zero : (X : K[X]) ≠ 0)
  apply FaithfulSMul.algebraMap_injective K[X] W.CoordinateRing
  exact h.trans (map_zero _).symm

/-- The vertical coordinate is nonzero. -/
theorem coordinateY_ne_zero : W.coordinateY ≠ 0 := by
  change CoordinateRing.mk W Y ≠ 0
  rw [← CoordinateRing.basis_one]
  exact (CoordinateRing.basis W).ne_zero 1

/-- The horizontal coordinate cuts out a quotient of base-field dimension two. -/
theorem coordinateLength_coordinateX : W.coordinateLength W.coordinateX = 2 := by
  classical
  have h := W.coordinateLength_smul_basis X 0 (by
    simpa only [zero_smul, add_zero, Algebra.algebraMap_eq_smul_one, coordinateX]
      using W.coordinateX_ne_zero)
  simpa only [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, coordinateX,
    natDegree_X, ite_true, mul_one, Nat.max_zero] using h

/-- The vertical coordinate cuts out a quotient of base-field dimension three. -/
theorem coordinateLength_coordinateY : W.coordinateLength W.coordinateY = 3 := by
  classical
  have h := W.coordinateLength_smul_basis 0 1 (by
    simpa only [zero_smul, one_smul, zero_add] using W.coordinateY_ne_zero)
  simpa only [zero_smul, one_smul, zero_add, natDegree_zero, natDegree_one,
    ite_eq_right one_ne_zero, mul_zero, Nat.zero_max] using h

/-- An element of quotient dimension two is affine-linear in the horizontal
coordinate with nonzero leading coefficient. -/
theorem exists_linear_of_coordinateLength_eq_two (z : W.CoordinateRing) (hz : z ≠ 0)
    (h : W.coordinateLength z = 2) :
    ∃ a r : K, a ≠ 0 ∧
      z = algebraMap K W.CoordinateRing a * W.coordinateX + algebraMap K W.CoordinateRing r := by
  classical
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  have hLength := (W.coordinateLength_smul_basis p q hz).symm.trans h
  have hq : q = 0 := by
    by_contra hn
    rw [ite_eq_right hn] at hLength
    have hle := le_max_right (2 * p.natDegree) (2 * q.natDegree + 3)
    omega
  rw [ite_eq_left hq, Nat.max_zero] at hLength
  have hp : p.natDegree = 1 := by omega
  have hpForm := eq_X_add_C_of_natDegree_le_one hp.le
  have ha : p.coeff 1 ≠ 0 := by
    intro hzero
    rw [hpForm, hzero, C_0, zero_mul, zero_add, natDegree_C] at hp
    omega
  refine ⟨p.coeff 1, p.coeff 0, ha, ?_⟩
  rw [hq, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one]
  calc
    _ = algebraMap K[X] W.CoordinateRing (C (p.coeff 1) * X + C (p.coeff 0)) :=
      congrArg (algebraMap K[X] W.CoordinateRing) hpForm
    _ = _ := by simp only [map_add, map_mul, coefficientMap_C, coordinateX]

/-- An element of quotient dimension three is a nonzero multiple of the
vertical coordinate plus an affine-linear horizontal term. -/
theorem exists_linear_of_coordinateLength_eq_three (z : W.CoordinateRing) (hz : z ≠ 0)
    (h : W.coordinateLength z = 3) :
    ∃ c s t : K, c ≠ 0 ∧
      z = algebraMap K W.CoordinateRing c * W.coordinateY +
        algebraMap K W.CoordinateRing s * W.coordinateX + algebraMap K W.CoordinateRing t := by
  classical
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  have hLength := (W.coordinateLength_smul_basis p q hz).symm.trans h
  have hq : q ≠ 0 := by
    intro he
    rw [ite_eq_left he, Nat.max_zero] at hLength
    omega
  rw [ite_eq_right hq] at hLength
  have hqD : q.natDegree = 0 := by
    have hle := le_max_right (2 * p.natDegree) (2 * q.natDegree + 3)
    omega
  have hpD : p.natDegree ≤ 1 := by
    have hle := le_max_left (2 * p.natDegree) (2 * q.natDegree + 3)
    omega
  have hqForm := eq_C_of_natDegree_eq_zero hqD
  have hpForm := eq_X_add_C_of_natDegree_le_one hpD
  have hc : q.coeff 0 ≠ 0 := by
    intro hzero
    exact hq (hqForm.trans (by rw [hzero, C_0]))
  refine ⟨q.coeff 0, p.coeff 1, p.coeff 0, hc, ?_⟩
  simp only [Algebra.smul_def, mul_one]
  change algebraMap K[X] W.CoordinateRing p +
    algebraMap K[X] W.CoordinateRing q * W.coordinateY = _
  calc
    _ = algebraMap K[X] W.CoordinateRing (C (p.coeff 1) * X + C (p.coeff 0)) +
        algebraMap K[X] W.CoordinateRing (C (q.coeff 0)) * W.coordinateY :=
      congrArg₂ (fun p₀ q₀ => algebraMap K[X] W.CoordinateRing p₀ +
        algebraMap K[X] W.CoordinateRing q₀ * W.coordinateY) hpForm hqForm
    _ = _ := by
      simp only [map_add, map_mul, coefficientMap_C, coordinateX]
      ac_rfl

end WeierstrassCurve.Affine
