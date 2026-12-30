/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Product
public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.GoodReduction

/-!
# Polynomial roots of integral families

A monic generically separable polynomial having an integral root for
every integral choice of parameters has a polynomial root over the
fraction field. The proof uses congruences, bounds for the absolute
values of roots, and linear algebra over the fraction field.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

open Polynomial

variable {ι : Type} {R : Type*} [CommRing R]

private def inverseGrid {L : Type*} [Field L] (φ : R →+* L) (c : ι → R) (t : R) :
    MvPolynomial ι L →+* MvPolynomial ι L :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i ↦
    MvPolynomial.C (φ t)⁻¹ * (MvPolynomial.X i - MvPolynomial.C (φ (c i)))

private theorem inverseGrid_comp {L : Type*} [Field L] (φ : R →+* L)
    (hφ : Function.Injective φ) (c : ι → R) {t : R} (ht : t ≠ 0) :
    (inverseGrid φ c t).comp (affineSubstitution c t φ) = MvPolynomial.map φ := by
  have ht' : φ t ≠ 0 := by rw [← map_zero φ]; exact hφ.ne ht
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, affineSubstitution, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      inverseGrid, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
  intro i
  rw [RingHom.comp_apply, affineSubstitution, MvPolynomial.eval₂Hom_X', map_add, map_mul,
    inverseGrid, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht', map_one, one_mul,
    add_sub_cancel, MvPolynomial.map_X]

/-- An integral family of positive degree, monic and separable at the
generic point, has a polynomial root over the fraction field if it has
integral roots at all integral parameter values. -/
theorem exists_polynomial_root [Finite ι] [IsDomain R] [Infinite R]
    [UniqueFactorizationMonoid R] (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L]
    (v : AbsoluteValue R ℕ) (hv : ∃ w, 1 < v w) {F : Polynomial (MvPolynomial ι R)}
    (hF : F.Monic) (hd : F.natDegree ≠ 0) {K : Type*} [Field K]
    (φ : MvPolynomial ι R →+* K) (hφ : Function.Injective φ) (hs : (F.map φ).Separable)
    (hroot : ∀ x : ι → R, ∃ y : R, (fibre F x).eval y = 0) :
    ∃ g : MvPolynomial ι L, eval₂ (MvPolynomial.map (algebraMap R L)) g F = 0 := by
  obtain ⟨c, p, hp, hp', hc⟩ := exists_simple_residues v hv hd φ hφ hs
  obtain ⟨t, g, ht, hg⟩ := exists_zero_substitution L v hF hroot hp hp' hc
  have h := congrArg (inverseGrid (algebraMap R L) c t) hg
  rw [map_zero, substitute, coe_eval₂RingHom, hom_eval₂,
    inverseGrid_comp _ (IsFractionRing.injective R L) c ht] at h
  exact ⟨_, h⟩

end HilbertianFields.IntegralSpecialization
