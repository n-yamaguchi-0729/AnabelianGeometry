/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.IntegralFamily
public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Scaling

/-!
# From rational roots in fibres to a generic root

Scaling by the leading coefficient reduces an arbitrary integral family
to the monic case, without imposing any nonvanishing condition on the
leading coefficient of the specializations.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

open Polynomial

variable {ι : Type} {R L : Type*} [CommRing R] [IsDomain R] [Infinite R]
  [Field L] [Algebra R L] [IsFractionRing R L]

private theorem degree_ne_zero_of_fibre_roots {P : Polynomial (MvPolynomial ι R)}
    (hP : P ≠ 0)
    (hroot : ∀ v : ι → R, ∃ b : L,
      eval₂ ((algebraMap R L).comp (MvPolynomial.eval v)) b P = 0) :
    P.natDegree ≠ 0 := by
  intro hd
  apply hP
  have h : P.coeff 0 = 0 := by
    apply MvPolynomial.funext
    intro v
    obtain ⟨b, hb⟩ := hroot v
    rw [eq_C_of_natDegree_eq_zero hd, eval₂_C, RingHom.comp_apply,
      _root_.map_eq_zero_iff _ (IsFractionRing.injective R L)] at hb
    rw [map_zero (MvPolynomial.eval v), hb]
  rw [eq_C_of_natDegree_eq_zero hd, h, map_zero]

/-- A generically separable polynomial with integral coefficients that has
a rational root at every integral specialization already has a root in
any field containing the rational function field of the parameters. -/
theorem exists_generic_root_integral [Finite ι] [UniqueFactorizationMonoid R]
    (w : AbsoluteValue R ℕ) (hw : ∃ a, 1 < w a) {K : Type*} [Field K]
    (φ : MvPolynomial ι L →+* K) (hφ : Function.Injective φ)
    (P : Polynomial (MvPolynomial ι R))
    (hs : (P.map (φ.comp (MvPolynomial.map (algebraMap R L)))).Separable)
    (hroot : ∀ v : ι → R, ∃ b : L,
      eval₂ ((algebraMap R L).comp (MvPolynomial.eval v)) b P = 0) :
    ∃ y : K, eval₂ (φ.comp (MvPolynomial.map (algebraMap R L))) y P = 0 := by
  let ψ := φ.comp (MvPolynomial.map (algebraMap R L))
  have hψ : Function.Injective ψ :=
    hφ.comp (MvPolynomial.map_injective _ (IsFractionRing.injective R L))
  have hP : P ≠ 0 := fun h ↦ hs.ne_zero ((Polynomial.map_eq_zero_iff hψ).mpr h)
  have hd := degree_ne_zero_of_fibre_roots hP hroot
  have hl : ψ P.leadingCoeff ≠ 0 := by
    rw [← map_zero ψ, hψ.ne_iff]
    exact leadingCoeff_ne_zero.mpr hP
  have hs' : (P.integralNormalization.map ψ).Separable := by
    rw [← integralNormalization_map ψ P hl]
    exact separable_integralNormalization hs
  have h : ∀ v : ι → R, ∃ y : R, (fibre P.integralNormalization v).eval y = 0 := by
    intro v
    obtain ⟨b, hb⟩ := hroot v
    exact exists_integral_scaled_root hd hb
  obtain ⟨g, hg⟩ := exists_polynomial_root L w hw (monic_integralNormalization hP)
    (by rw [natDegree_integralNormalization]; exact hd) ψ hψ hs' h
  have hg' := congrArg φ hg
  rw [hom_eval₂, map_zero] at hg'
  exact exists_root_of_normalization hd ψ hl hg'

end HilbertianFields.IntegralSpecialization
