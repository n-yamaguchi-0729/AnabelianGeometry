/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Newton
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Height
public import Mathlib.FieldTheory.Separable

/-!
# A grid origin with simple residues

The resultant of a generically separable family with its derivative
does not vanish identically. At any integral point avoiding this
resultant, any coprime prime gives only simple roots.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

open Polynomial

variable {ι : Type} {R : Type*} [CommRing R]

private theorem resultant_ne_zero_of_separable (F : Polynomial (MvPolynomial ι R))
    {K : Type*} [Field K] (φ : MvPolynomial ι R →+* K) (hφ : Function.Injective φ)
    (hs : (F.map φ).Separable) : F.resultant F.derivative ≠ 0 := by
  have h := resultant_ne_zero (F.map φ) (F.map φ).derivative hs
  rw [derivative_map, natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ,
    resultant_map_map] at h
  exact fun hz ↦ h (by rw [hz, map_zero])

private theorem simpleResidues_of_resultant {F : Polynomial (MvPolynomial ι R)}
    (hd : F.natDegree ≠ 0) (c : ι → R) (p : R)
    (h : IsCoprime p (MvPolynomial.eval c (F.resultant F.derivative))) :
    SimpleResidues F c p := by
  obtain ⟨A, B, _, _, hAB⟩ :=
    exists_mul_add_mul_eq_C_resultant F F.derivative le_rfl le_rfl (Or.inl hd)
  intro z hz
  have h₁ := congrArg (eval₂RingHom (MvPolynomial.eval c) z) hAB
  rw [map_add, map_mul, map_mul, coe_eval₂RingHom, eval₂_C] at h₁
  rw [← h₁, add_comm] at h
  obtain ⟨k, hk⟩ := hz
  unfold fibre at hk ⊢
  rw [eval_map] at hk
  rw [derivative_map, eval_map]
  rw [hk, mul_assoc p] at h
  exact h.of_add_mul_left_right.of_isCoprime_of_dvd_right (dvd_mul_right _ _)

/-- A generically separable family of positive degree has a grid origin
and a prime of absolute value greater than one at which all residual
roots are simple. -/
theorem exists_simple_residues [Infinite R] [IsDomain R] [UniqueFactorizationMonoid R]
    (v : AbsoluteValue R ℕ) (hv : ∃ w, 1 < v w) {F : Polynomial (MvPolynomial ι R)}
    (hd : F.natDegree ≠ 0) {K : Type*} [Field K] (φ : MvPolynomial ι R →+* K)
    (hφ : Function.Injective φ) (hs : (F.map φ).Separable) :
    ∃ (c : ι → R) (p : R), Prime p ∧ 1 < v p ∧ SimpleResidues F c p := by
  have hr := resultant_ne_zero_of_separable F φ hφ hs
  obtain ⟨c, hc⟩ : ∃ c : ι → R, MvPolynomial.eval c (F.resultant F.derivative) ≠ 0 := by
    by_contra! h
    exact hr (MvPolynomial.funext fun x ↦ (h x).trans (map_zero _).symm)
  obtain ⟨p, hp, hp', hpc⟩ := exists_large_prime_coprime v hv hc
  exact ⟨c, p, hp, hp', simpleResidues_of_resultant hd c p hpc⟩

end HilbertianFields.IntegralSpecialization
