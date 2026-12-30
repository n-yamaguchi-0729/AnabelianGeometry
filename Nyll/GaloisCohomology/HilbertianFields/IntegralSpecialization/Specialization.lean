/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.ClearDenominators

/-!
# Integral specializations with no root in the fraction field

The proof applies to a unique factorization domain with a
natural-valued absolute value taking some value greater than one.
Multiplying by a parameter polynomial enforces the avoidance of its
zero locus.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial IntegralSpecialization

variable {ι : Type} [Finite ι] {R L : Type*} [CommRing R] [IsDomain R]
  [UniqueFactorizationMonoid R] [Field L] [Algebra R L] [IsFractionRing R L]

/-- A separable polynomial without a generic rational function root retains
the absence of roots in the fraction field at an integral parameter value
off any prescribed proper hypersurface. -/
theorem exists_integral_eval_no_root (w : AbsoluteValue R ℕ) (hw : ∃ a, 1 < w a)
    (p : Polynomial (MvPolynomial ι L)) (q : MvPolynomial ι L) (hq : q ≠ 0)
    (hs : (p.map (algebraMap (MvPolynomial ι L) (FractionRing (MvPolynomial ι L)))).Separable)
    (h : ∀ x : FractionRing (MvPolynomial ι L), Polynomial.aeval x p ≠ 0) :
    ∃ n : ι → R, MvPolynomial.eval (algebraMap R L ∘ n) q ≠ 0 ∧
      ∀ b : L, Polynomial.eval₂ (MvPolynomial.eval (algebraMap R L ∘ n)) b p ≠ 0 := by
  have : Infinite R := by
    by_contra! hf
    obtain ⟨a, ha⟩ := hw
    obtain ⟨T, hT⟩ := (Set.finite_range w).bddAbove
    obtain ⟨_, t, _, ht⟩ := exists_large_spacing w ha T
    exact ht.not_ge (hT ⟨t, rfl⟩)
  by_contra! hn
  let φ := algebraMap (MvPolynomial ι L) (FractionRing (MvPolynomial ι L))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hs' := separable_map_C_mul φ hφ hs hq
  have hroot : ∀ v : ι → R, ∃ b : L,
      eval₂ (MvPolynomial.eval (algebraMap R L ∘ v)) b (C q * p) = 0 := by
    intro v
    by_cases hv : MvPolynomial.eval (algebraMap R L ∘ v) q = 0
    · exact ⟨0, by rw [eval₂_mul, eval₂_C, hv, zero_mul]⟩
    obtain ⟨b, hb⟩ := hn v hv
    exact ⟨b, by rw [eval₂_mul, hb, mul_zero]⟩
  obtain ⟨x, hx⟩ := exists_generic_root w hw φ hφ _ hs' hroot
  rw [eval₂_mul, eval₂_C] at hx
  apply h x
  rw [aeval_def]
  exact (mul_eq_zero.mp hx).resolve_left (by rw [← map_zero φ]; exact hφ.ne hq)

end HilbertianFields
