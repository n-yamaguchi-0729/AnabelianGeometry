/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.GenericRoot
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Localization.Integral

/-!
# Clearing denominators in a family of polynomials

The localized coefficient ring describes a single integral multiple of
a family, independently of the parameter values.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

open Polynomial

variable {ι : Type} {R L : Type*} [CommRing R] [Field L] [Algebra R L]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
private theorem exists_integral_multiple [IsDomain R] [IsFractionRing R L]
    (p : Polynomial (MvPolynomial ι L)) :
    ∃ (P : Polynomial (MvPolynomial ι R)) (a : MvPolynomial ι L), a ≠ 0 ∧
      P.map (MvPolynomial.map (algebraMap R L)) = C a * p := by
  let S := (nonZeroDivisors R).map (MvPolynomial.C (σ := ι))
  obtain ⟨b, hb, he⟩ := IsLocalization.integerNormalization_spec S p
  rw [← algebraMap_smul (MvPolynomial ι L) b p, smul_eq_C_mul, MvPolynomial.algebraMap_def] at he
  refine ⟨IsLocalization.integerNormalization S p, _, ?_, he⟩
  obtain ⟨z, hz, rfl⟩ := hb
  rw [MvPolynomial.map_C, ← map_zero (MvPolynomial.C (σ := ι) (R := L)),
    (MvPolynomial.C_injective ι L).ne_iff, ← map_zero (algebraMap R L),
    (IsFractionRing.injective R L).ne_iff]
  exact nonZeroDivisors.ne_zero hz

private theorem eval_cast_comp (v : ι → R) :
    (MvPolynomial.eval (algebraMap R L ∘ v)).comp (MvPolynomial.map (algebraMap R L)) =
      (algebraMap R L).comp (MvPolynomial.eval v) := by
  apply RingHom.ext
  exact fun g ↦ (MvPolynomial.map_eval (algebraMap R L) v g).symm

/-- Multiplication by a nonzero parameter polynomial preserves generic
separability under a coefficient embedding into a field. -/
theorem separable_map_C_mul {R K : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (hφ : Function.Injective φ) {p : R[X]} (hs : (p.map φ).Separable)
    {a : R} (ha : a ≠ 0) : ((C a * p).map φ).Separable := by
  rw [Polynomial.map_mul, Polynomial.map_C]
  have h : φ a ≠ 0 := by rw [← map_zero φ, hφ.ne_iff]; exact ha
  exact Separable.unit_mul ((isUnit_iff_ne_zero.mpr h).map C) hs

/-- Rational roots at every integral point give a generic root of any
separable family over the fraction field. -/
theorem exists_generic_root [Finite ι] [IsDomain R] [Infinite R] [UniqueFactorizationMonoid R]
    [IsFractionRing R L] (w : AbsoluteValue R ℕ) (hw : ∃ a, 1 < w a) {K : Type*} [Field K]
    (φ : MvPolynomial ι L →+* K) (hφ : Function.Injective φ)
    (p : Polynomial (MvPolynomial ι L)) (hs : (p.map φ).Separable)
    (hroot : ∀ v : ι → R, ∃ b : L, eval₂ (MvPolynomial.eval (algebraMap R L ∘ v)) b p = 0) :
    ∃ y : K, eval₂ φ y p = 0 := by
  obtain ⟨P, a, ha, he⟩ := exists_integral_multiple (R := R) p
  have hs' : (P.map (φ.comp (MvPolynomial.map (algebraMap R L)))).Separable := by
    rw [← Polynomial.map_map, he]
    exact separable_map_C_mul φ hφ hs ha
  have hroot' : ∀ v : ι → R, ∃ b : L,
      eval₂ ((algebraMap R L).comp (MvPolynomial.eval v)) b P = 0 := by
    intro v
    obtain ⟨b, hb⟩ := hroot v
    refine ⟨b, ?_⟩
    rw [← eval_cast_comp, ← eval₂_map, he, eval₂_mul, hb, mul_zero]
  obtain ⟨y, hy⟩ := exists_generic_root_integral w hw φ hφ P hs' hroot'
  rw [← eval₂_map, he, eval₂_mul, eval₂_C] at hy
  refine ⟨y, (mul_eq_zero.mp hy).resolve_left ?_⟩
  rw [← map_zero φ]
  exact hφ.ne ha

end HilbertianFields.IntegralSpecialization
