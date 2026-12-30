/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Tactic.LinearCombination
public import Nyll.AlgebraicCurves.Models.FunctionFields.WeierstrassCoordinateWeights

/-! # Isomorphisms of Weierstrass coordinate rings with `a₁ = a₃ = 0` -/

public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] {W W' : WeierstrassCurve.Affine K}

private def cubicRhs (V : WeierstrassCurve.Affine K) : K[X] :=
  X ^ 3 + C V.a₂ * X ^ 2 + C V.a₄ * X + C V.a₆

private theorem coordinateY_sq (V : WeierstrassCurve.Affine K)
    (ha₁ : V.a₁ = 0) (ha₃ : V.a₃ = 0) :
    V.coordinateY ^ 2 = algebraMap K[X] V.CoordinateRing (cubicRhs V) := by
  have hpoly : V.polynomial = Y ^ 2 - C (cubicRhs V) := by
    simp only [WeierstrassCurve.Affine.polynomial, ha₁, ha₃, map_zero, zero_mul, add_zero, cubicRhs]
  have h : CoordinateRing.mk V (Y ^ 2 - C (cubicRhs V)) = 0 :=
    (congrArg (CoordinateRing.mk V) hpoly).symm.trans AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

private theorem polynomialScalars_C (V : WeierstrassCurve.Affine K) (c : K) :
    algebraMap K[X] V.CoordinateRing (C c) = algebraMap K V.CoordinateRing c :=
  (IsScalarTower.algebraMap_apply K K[X] V.CoordinateRing c).symm

private theorem map_polynomial_of_coordinateX
    (F : W.CoordinateRing ≃ₐ[K] W'.CoordinateRing) (a r : K)
    (hX : F W.coordinateX = algebraMap K W'.CoordinateRing a * W'.coordinateX +
      algebraMap K W'.CoordinateRing r) :
    F (algebraMap K[X] W.CoordinateRing (cubicRhs W)) =
      let P : K[X] := C a * X + C r
      algebraMap K[X] W'.CoordinateRing
        (P ^ 3 + C W.a₂ * P ^ 2 + C W.a₄ * P + C W.a₆) := by
  dsimp only
  simp only [coordinateX] at hX
  simp only [cubicRhs, map_add, map_pow, map_mul, polynomialScalars_C, AlgEquiv.commutes, hX]

variable [CharZero K]

private theorem cubic_identity_of_coordinateRingEquiv
    (F : W.CoordinateRing ≃ₐ[K] W'.CoordinateRing)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (h₁' : W'.a₁ = 0) (h₃' : W'.a₃ = 0)
    (a r c s t : K) (hc : c ≠ 0)
    (hX : F W.coordinateX = algebraMap K W'.CoordinateRing a * W'.coordinateX +
      algebraMap K W'.CoordinateRing r)
    (hY : F W.coordinateY = algebraMap K W'.CoordinateRing c * W'.coordinateY +
      algebraMap K W'.CoordinateRing s * W'.coordinateX + algebraMap K W'.CoordinateRing t) :
    let P : K[X] := C a * X + C r
    C (c ^ 2) * cubicRhs W' = P ^ 3 + C W.a₂ * P ^ 2 + C W.a₄ * P + C W.a₆ := by
  intro P
  let A := algebraMap K[X] W'.CoordinateRing
  let Q : K[X] := C s * X + C t
  let C₂ : K[X] := C (2 : K)
  let R : K[X] := P ^ 3 + C W.a₂ * P ^ 2 + C W.a₄ * P + C W.a₆
  have hY' : F W.coordinateY = A (C c) * W'.coordinateY + A Q := by
    rw [hY, add_assoc]
    simp only [A, Q, map_add, map_mul, polynomialScalars_C, coordinateX]
  have hRing : (A (C c) * W'.coordinateY + A Q) ^ 2 = A R := by
    rw [← hY', ← map_pow, coordinateY_sq W h₁ h₃]
    exact map_polynomial_of_coordinateX F a r hX
  have hs : A ((C c) ^ 2 * cubicRhs W' + Q ^ 2 - R) +
      A (C₂ * C c * Q) * W'.coordinateY = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, ← coordinateY_sq W' h₁' h₃', A,
      C₂, polynomialScalars_C, map_ofNat]
    rw [← hRing]
    simp only [A, polynomialScalars_C]
    ring
  have hs' : ((C c) ^ 2 * cubicRhs W' + Q ^ 2 - R) • (1 : W'.CoordinateRing) +
      (C₂ * C c * Q) • CoordinateRing.mk W' Y = 0 := by
    simpa only [Algebra.smul_def, mul_one, coordinateY, A] using hs
  obtain ⟨hconstant, hvertical⟩ := CoordinateRing.smul_basis_eq_zero hs'
  have hQ : Q = 0 := (mul_eq_zero.mp hvertical).resolve_left
    (mul_ne_zero (C_ne_zero.mpr (by norm_num)) (C_ne_zero.mpr hc))
  rw [hQ, zero_pow two_ne_zero, add_zero, sub_eq_zero] at hconstant
  exact (map_pow C c 2).symm ▸ hconstant

omit [CharZero K] in
private theorem cubic_coefficients (a r c : K)
    (h : let P : K[X] := C a * X + C r
      C (c ^ 2) * cubicRhs W' = P ^ 3 + C W.a₂ * P ^ 2 + C W.a₄ * P + C W.a₆) :
    c ^ 2 = a ^ 3 ∧
      c ^ 2 * W'.a₂ = a ^ 2 * (3 * r + W.a₂) ∧
      c ^ 2 * W'.a₄ = a * (3 * r ^ 2 + 2 * r * W.a₂ + W.a₄) ∧
      c ^ 2 * W'.a₆ = r ^ 3 + r ^ 2 * W.a₂ + r * W.a₄ + W.a₆ := by
  have hExpanded :
      C (c ^ 2 - a ^ 3) * X ^ 3 + C (c ^ 2 * W'.a₂ - a ^ 2 * (3 * r + W.a₂)) * X ^ 2 +
          C (c ^ 2 * W'.a₄ - a * (3 * r ^ 2 + 2 * r * W.a₂ + W.a₄)) * X +
        C (c ^ 2 * W'.a₆ - (r ^ 3 + r ^ 2 * W.a₂ + r * W.a₄ + W.a₆)) = 0 := by
    calc
      _ = C (c ^ 2) * cubicRhs W' -
          ((C a * X + C r) ^ 3 + C W.a₂ * (C a * X + C r) ^ 2 +
            C W.a₄ * (C a * X + C r) + C W.a₆) := by
        simp only [cubicRhs, map_add, map_sub, map_pow, map_mul, map_ofNat]
        ring
      _ = 0 := sub_eq_zero.mpr h
  have hh (n : ℕ) := congrArg (fun p : K[X] => p.coeff n) hExpanded
  refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
  · convert hh 3 using 1 <;>
      norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero,
        ite_true, ite_false, zero_add, add_zero]
  · convert hh 2 using 1 <;>
      norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero,
        ite_true, ite_false, zero_add, add_zero]
  · convert hh 1 using 1 <;>
      norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero,
        ite_true, ite_false, zero_add, add_zero]
  · convert hh 0 using 1 <;>
      norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero,
        ite_true, ite_false, zero_add, add_zero]

private theorem variableChange_of_cubic_coefficients
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (h₁' : W'.a₁ = 0) (h₃' : W'.a₃ = 0)
    (a r c : K) (ha : a ≠ 0) (hc : c ≠ 0)
    (hLead : c ^ 2 = a ^ 3)
    (h₂ : c ^ 2 * W'.a₂ = a ^ 2 * (3 * r + W.a₂))
    (h₄ : c ^ 2 * W'.a₄ = a * (3 * r ^ 2 + 2 * r * W.a₂ + W.a₄))
    (h₆ : c ^ 2 * W'.a₆ = r ^ 3 + r ^ 2 * W.a₂ + r * W.a₄ + W.a₆) :
    ∃ v : VariableChange K, v • W = W' := by
  let u := c / a
  have hu : u ≠ 0 := div_ne_zero hc ha
  have hu₂ : u ^ 2 = a := by
    change (c / a) ^ 2 = a
    rw [div_pow, div_eq_iff (pow_ne_zero _ ha)]
    linear_combination hLead
  have hu₃ : u ^ 3 = c := by
    calc
      u ^ 3 = u ^ 2 * u := by ring
      _ = a * (c / a) := by rw [hu₂]
      _ = c := mul_div_cancel₀ c ha
  have hu₄ : u ^ 4 = a ^ 2 := by rw [show u ^ 4 = (u ^ 2) ^ 2 from by ring, hu₂]
  have hu₆ : u ^ 6 = c ^ 2 := by rw [show u ^ 6 = (u ^ 3) ^ 2 from by ring, hu₃]
  refine ⟨⟨Units.mk0 u hu, r, 0, 0⟩, ?_⟩
  rw [variableChange_def]
  ext
  · simp only [h₁, h₁', mul_zero, add_zero]
  · simp only [zero_mul, sub_zero, zero_pow two_ne_zero]
    change u⁻¹ ^ 2 * (W.a₂ + 3 * r) = W'.a₂
    rw [inv_pow, inv_mul_eq_div, div_eq_iff (pow_ne_zero _ hu), hu₂]
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linear_combination -h₂ + W'.a₂ * hLead
  · simp only [h₁, h₃, h₃', mul_zero, add_zero]
  · simp only [mul_zero, zero_mul, sub_zero, add_zero]
    change u⁻¹ ^ 4 * (W.a₄ + 2 * r * W.a₂ + 3 * r ^ 2) = W'.a₄
    rw [inv_pow, inv_mul_eq_div, div_eq_iff (pow_ne_zero _ hu), hu₄]
    apply mul_left_cancel₀ ha
    linear_combination -h₄ + W'.a₄ * hLead
  · simp only [mul_zero, zero_mul, sub_zero, zero_pow two_ne_zero]
    change u⁻¹ ^ 6 * (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3) = W'.a₆
    rw [inv_pow, inv_mul_eq_div, div_eq_iff (pow_ne_zero _ hu), hu₆]
    linear_combination -h₆

/-- A coefficient-linear isomorphism of the affine coordinate rings identifies
the two Weierstrass equations up to admissible variable change. -/
theorem exists_variableChange_of_coordinateRingEquiv
    (e : W.CoordinateRing ≃ₐ[K] W'.CoordinateRing)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (h₁' : W'.a₁ = 0) (h₃' : W'.a₃ = 0) :
    ∃ V : VariableChange K, V • W = W' := by
  have hx := (coordinateLength_map W e W.coordinateX).trans W.coordinateLength_coordinateX
  have hy := (coordinateLength_map W e W.coordinateY).trans W.coordinateLength_coordinateY
  obtain ⟨a, r, ha, hX⟩ := W'.exists_linear_of_coordinateLength_eq_two (e W.coordinateX)
    (fun hh => W.coordinateX_ne_zero (e.injective (hh.trans (map_zero e).symm))) hx
  obtain ⟨c, s, t, hc, hY⟩ := W'.exists_linear_of_coordinateLength_eq_three (e W.coordinateY)
    (fun hh => W.coordinateY_ne_zero (e.injective (hh.trans (map_zero e).symm))) hy
  obtain ⟨hLead, h₂, h₄, h₆⟩ := cubic_coefficients a r c
    (cubic_identity_of_coordinateRingEquiv e h₁ h₃ h₁' h₃' a r c s t hc hX hY)
  exact variableChange_of_cubic_coefficients h₁ h₃ h₁' h₃' a r c ha hc hLead h₂ h₄ h₆

/-- A coefficient-linear isomorphism of affine coordinate rings preserves the
elliptic j-invariant. -/
theorem j_eq_of_coordinateRingEquiv [W.IsElliptic] [W'.IsElliptic]
    (e : W.CoordinateRing ≃ₐ[K] W'.CoordinateRing)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (h₁' : W'.a₁ = 0) (h₃' : W'.a₃ = 0) : W.j = W'.j := by
  obtain ⟨V, hV⟩ := exists_variableChange_of_coordinateRingEquiv e h₁ h₃ h₁' h₃'
  have hJ : (V • W).j = W'.j := by
    cases hV
    rfl
  exact (variableChange_j W V).symm.trans hJ

end WeierstrassCurve.Affine
