/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Affine
public import Mathlib.Algebra.Polynomial.Identities
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Congruences on a grid

If reduction at the origin has only simple roots modulo a prime, two
roots at different grid points that agree modulo the prime already agree
modulo the entire grid spacing, provided this is a power of that prime.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

open Polynomial

variable {ι : Type} {R : Type*} [CommRing R]

/-- The specialized polynomial respects congruences modulo the grid spacing. -/
theorem dvd_fibre_sub (F : Polynomial (MvPolynomial ι R)) (c : ι → R) (t : R)
    (n : ι → R) {z y : R} (h : t ∣ y - z) :
    t ∣ (fibre F (latticePoint c t n)).eval y - (fibre F c).eval z := by
  let I := Ideal.span {t}
  have ht : Ideal.Quotient.mk I t = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have hy : Ideal.Quotient.mk I y = Ideal.Quotient.mk I z :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)
  have he : (Ideal.Quotient.mk I).comp (MvPolynomial.eval (latticePoint c t n)) =
      (Ideal.Quotient.mk I).comp (MvPolynomial.eval c) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, MvPolynomial.eval_C, RingHom.comp_apply, MvPolynomial.eval_C]
    intro i
    rw [RingHom.comp_apply, MvPolynomial.eval_X, RingHom.comp_apply, MvPolynomial.eval_X,
      latticePoint, map_add, map_mul, ht, zero_mul, add_zero]
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq (I := I)).mp
  rw [fibre, fibre, eval_map, eval_map, hom_eval₂, hom_eval₂, hy, he]

/-- A root at any grid point reduces to a root at the origin. -/
theorem dvd_origin_of_root {F : Polynomial (MvPolynomial ι R)} {c n : ι → R}
    {t y : R} (h : (fibre F (latticePoint c t n)).eval y = 0) :
    t ∣ (fibre F c).eval y := by
  have he := dvd_fibre_sub F c t n (z := y) (y := y) (by rw [sub_self]; exact dvd_zero _)
  rwa [h, zero_sub, dvd_neg] at he

/-- Derivatives in the distinguished variable obey the same congruence. -/
theorem dvd_fibre_derivative_sub (F : Polynomial (MvPolynomial ι R)) (c : ι → R)
    (t : R) (n : ι → R) {z y : R} (h : t ∣ y - z) :
    t ∣ (fibre F (latticePoint c t n)).derivative.eval y - (fibre F c).derivative.eval z := by
  unfold fibre
  rw [derivative_map, derivative_map]
  exact dvd_fibre_sub F.derivative c t n h

/-- Coprimality with the modulus depends only on the residue. -/
theorem isCoprime_of_dvd_sub {p a b : R} (ha : IsCoprime p a) (h : p ∣ b - a) :
    IsCoprime p b := by
  obtain ⟨k, hk⟩ := h
  rw [sub_eq_iff_eq_add'.mp hk]
  exact ha.add_mul_left_right k

/-- Factor the difference of two polynomial values, retaining the first
derivative explicitly. -/
theorem exists_eval_sub_factor (f : R[X]) (a b : R) :
    ∃ k : R, f.eval b - f.eval a = (f.derivative.eval a + k * (b - a)) * (b - a) := by
  obtain ⟨k, h⟩ := binom_expansion f a (b - a)
  rw [add_sub_cancel, pow_two, ← mul_assoc k, add_assoc, ← add_mul] at h
  exact ⟨k, sub_eq_of_eq_add' h⟩

/-- Lifting uniqueness across grid points for a simple residue, formulated
with a root of the origin polynomial modulo the spacing. -/
theorem grid_root_congruence {F : Polynomial (MvPolynomial ι R)} {c n : ι → R}
    {p t z y : R} {m : ℕ} (ht : t = p ^ (m + 1))
    (hz : t ∣ (fibre F c).eval z) (hs : IsCoprime p ((fibre F c).derivative.eval z))
    (hy : (fibre F (latticePoint c t n)).eval y = 0) (h : p ∣ y - z) :
    t ∣ y - z := by
  have hp : p ∣ t := ht ▸ dvd_pow_self p (Nat.succ_ne_zero m)
  have hzz : t ∣ z - z := by rw [sub_self]; exact dvd_zero _
  obtain ⟨k, hk⟩ := exists_eval_sub_factor (fibre F (latticePoint c t n)) z y
  have hd := hp.trans (dvd_fibre_derivative_sub F c t n hzz)
  have h₁ := isCoprime_of_dvd_sub hs hd
  have h₂ := isCoprime_of_dvd_sub h₁ (b := _ + k * (y - z))
    (by rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right h k)
  apply IsCoprime.dvd_of_dvd_mul_left (h₂.pow_left.of_isCoprime_of_dvd_left (dvd_of_eq ht))
  rw [← hk, hy, zero_sub, dvd_neg]
  exact (dvd_sub_left hz).mp (dvd_fibre_sub F c t n hzz)

end HilbertianFields.IntegralSpecialization
