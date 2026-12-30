/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Affine
public import Mathlib.RingTheory.Polynomial.IntegralNormalization
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.FieldTheory.Separable

/-!
# Scaling the distinguished variable

Multiplying roots by the leading coefficient gives a monic family. This
preserves generic separability even when differentiation reduces the
degree by more than one. At an integral
parameter, any root of the original family in the fraction field
gives an integral root of the monic one, even if the leading coefficient vanishes there.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

open Polynomial

variable {ι : Type}

variable {K : Type*} [Field K]

private theorem derivative_scaleRoots (f : K[X]) (r : K) :
    (f.scaleRoots r).derivative =
      f.derivative.scaleRoots r * C (r ^ (f.natDegree - 1 - f.derivative.natDegree)) := by
  ext n
  rw [coeff_mul_C, coeff_derivative, coeff_scaleRoots, coeff_scaleRoots, mul_right_comm,
    ← coeff_derivative]
  by_cases hn : f.derivative.natDegree < n
  · rw [coeff_eq_zero_of_natDegree_lt hn, zero_mul, zero_mul, zero_mul]
  have hd := natDegree_derivative_le f
  have he : f.natDegree - (n + 1) =
      f.derivative.natDegree - n + (f.natDegree - 1 - f.derivative.natDegree) := by omega
  rw [he, pow_add, mul_assoc]

/-- The monic normalization of a separable polynomial over a field
remains separable in every characteristic. -/
theorem separable_integralNormalization {f : K[X]} (hs : f.Separable) :
    f.integralNormalization.Separable := by
  apply Separable.of_mul_left (g := C f.leadingCoeff)
  rw [integralNormalization_mul_C_leadingCoeff, Separable, derivative_scaleRoots]
  have hl := isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hs.ne_zero)
  refine (isCoprime_scaleRoots _ _ _ hl hs).mul_right ?_
  exact isCoprime_one_right.of_isCoprime_of_dvd_right (((hl.pow _).map C).dvd)

/-- A root of the monic normalization yields a root of the original polynomial
by dividing by its nonzero leading coefficient. -/
theorem exists_root_of_normalization {R : Type*} [CommRing R] {f : R[X]} (hd : f.natDegree ≠ 0)
    (φ : R →+* K) (hl : φ f.leadingCoeff ≠ 0)
    {x : K} (hx : eval₂ φ x f.integralNormalization = 0) : ∃ y : K, eval₂ φ y f = 0 := by
  refine ⟨x / φ f.leadingCoeff, ?_⟩
  have h := integralNormalization_eval₂_leadingCoeff_mul (Nat.one_le_iff_ne_zero.mpr hd)
    φ (x / φ f.leadingCoeff)
  rw [mul_div_cancel₀ _ hl, hx] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hl)

variable {R L : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [Field L] [Algebra R L] [IsFractionRing R L]

private theorem exists_integral_root {f : R[X]} (hf : f.Monic) {r : L}
    (hr : eval₂ (algebraMap R L) r f = 0) : ∃ y : R, f.eval y = 0 := by
  have ha : f.aeval r = 0 := by rw [aeval_def, hr]
  obtain ⟨y, hy, _⟩ := exists_integer_of_is_root_of_monic hf ha
  rw [hy, aeval_def, eval₂_at_apply, ← map_zero (algebraMap R L)] at ha
  exact ⟨y, IsFractionRing.injective R L ha⟩

/-- Scaling a root in the fraction field of a possibly degenerate fibre
produces an integral root of the corresponding fibre of the monic normalization. -/
theorem exists_integral_scaled_root {P : Polynomial (MvPolynomial ι R)}
    (hd : P.natDegree ≠ 0) {v : ι → R} {b : L}
    (hb : eval₂ ((algebraMap R L).comp (MvPolynomial.eval v)) b P = 0) :
    ∃ y : R, (fibre P.integralNormalization v).eval y = 0 := by
  have hP : P ≠ 0 := fun h ↦ hd (h ▸ natDegree_zero)
  let φ := (algebraMap R L).comp (MvPolynomial.eval v)
  apply exists_integral_root ((monic_integralNormalization hP).map _)
    (r := φ P.leadingCoeff * b)
  rw [eval₂_map, integralNormalization_eval₂_leadingCoeff_mul
    (Nat.one_le_iff_ne_zero.mpr hd), hb, mul_zero]

end HilbertianFields.IntegralSpecialization
