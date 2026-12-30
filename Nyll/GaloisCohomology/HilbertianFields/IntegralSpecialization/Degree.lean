/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Affine
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Degree bounds on affine grids

Only uniformity in the origin and the spacing is needed. In particular the
degree bounds need not be sharp.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

open Polynomial

variable {ι : Type} {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)

/-- The same degree bound works for every affine parameter substitution. -/
theorem exists_affine_degree (a : MvPolynomial ι R) :
    ∃ D : ℕ, ∀ (c : ι → R) (t : R), (affineSubstitution c t φ a).totalDegree ≤ D := by
  induction a using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun c t ↦ ?_⟩
    rw [affineSubstitution, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      MvPolynomial.totalDegree_C]
  | add a b ha hb =>
    obtain ⟨D, hD⟩ := ha
    obtain ⟨E, hE⟩ := hb
    refine ⟨max D E, fun c t ↦ ?_⟩
    rw [map_add]
    exact (MvPolynomial.totalDegree_add ..).trans (max_le_max (hD c t) (hE c t))
  | mul_X a i ha =>
    obtain ⟨D, hD⟩ := ha
    refine ⟨D + 1, fun c t ↦ ?_⟩
    rw [map_mul]
    apply (MvPolynomial.totalDegree_mul ..).trans
    refine Nat.add_le_add (hD c t) ?_
    rw [affineSubstitution, MvPolynomial.eval₂Hom_X']
    apply (MvPolynomial.totalDegree_add ..).trans
    rw [MvPolynomial.totalDegree_C]
    refine max_le (Nat.zero_le _) ((MvPolynomial.totalDegree_mul ..).trans ?_)
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

/-- Substituting any polynomial of bounded total degree for the last variable
gives a uniform degree bound for the resulting polynomial in the grid indices. -/
theorem exists_substitution_degree (F : Polynomial (MvPolynomial ι R)) (D : ℕ) :
    ∃ E : ℕ, ∀ (c : ι → R) (t : R) (g : MvPolynomial ι S), g.totalDegree ≤ D →
      (substitute c t φ g F).totalDegree ≤ E := by
  induction F using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨E, hE⟩ := ha
    obtain ⟨E', hE'⟩ := hb
    refine ⟨max E E', fun c t g hg ↦ ?_⟩
    rw [map_add]
    exact (MvPolynomial.totalDegree_add ..).trans
      (max_le_max (hE c t g hg) (hE' c t g hg))
  | monomial n a =>
    obtain ⟨E, hE⟩ := exists_affine_degree φ a
    refine ⟨E + n * D, fun c t g hg ↦ ?_⟩
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, substitute, coe_eval₂RingHom,
      eval₂_C, eval₂_X]
    exact (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add (hE c t)
      ((MvPolynomial.totalDegree_pow ..).trans (Nat.mul_le_mul_left n hg)))

end HilbertianFields.IntegralSpecialization
