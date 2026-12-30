/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Congruences
public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Degree

/-!
# Polynomial approximation of integral roots

Newton correction with a fixed approximate inverse gives one polynomial
in the grid indices for all integral roots in a prescribed residue class.
Each step gains one power of the grid spacing. The degree bound depends
only on the family and the number of steps.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

open Polynomial

variable {ι : Type} {R : Type*} [CommRing R]

private theorem correction_dvd {f : R[X]} {t a y u : R} {d : ℕ}
    (hy : f.eval y = 0) (hu : t ∣ 1 - u * f.derivative.eval y)
    (ha : t ^ (d + 1) ∣ a - y) : t ^ (d + 1 + 1) ∣ a - u * f.eval a - y := by
  have h : t ∣ a - y := (dvd_pow_self t (Nat.succ_ne_zero d)).trans ha
  obtain ⟨k, hk⟩ := exists_eval_sub_factor f y a
  rw [hy, sub_zero] at hk
  have heq : a - u * f.eval a - y =
      (1 - u * (f.derivative.eval y + k * (a - y))) * (a - y) := by
    rw [sub_right_comm, hk, sub_mul, one_mul, mul_assoc u]
  rw [pow_succ', heq]
  exact mul_dvd_mul (by
    rw [mul_add, ← sub_sub]
    exact dvd_sub hu (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h k) u)) ha

variable [Nontrivial R]

private theorem exists_grid_approximation (F : Polynomial (MvPolynomial ι R)) (D : ℕ) :
    ∃ E : ℕ, ∀ (c : ι → R) (t z u : R), ∃ g : MvPolynomial ι R, g.totalDegree ≤ E ∧
      ∀ (n : ι → R) (y : R), (fibre F (latticePoint c t n)).eval y = 0 →
        t ∣ y - z → t ∣ 1 - u * (fibre F (latticePoint c t n)).derivative.eval y →
        t ^ (D + 1) ∣ MvPolynomial.eval n g - y := by
  induction D with
  | zero =>
    refine ⟨0, fun _ t z _ ↦ ⟨MvPolynomial.C z, (MvPolynomial.totalDegree_C _).le,
      fun n y _ h _ ↦ ?_⟩⟩
    rw [pow_one, MvPolynomial.eval_C]
    exact dvd_sub_comm.mp h
  | succ D ih =>
    obtain ⟨E, hE⟩ := ih
    obtain ⟨E', hE'⟩ := exists_substitution_degree (RingHom.id R) F E
    refine ⟨max E E', fun c t z u ↦ ?_⟩
    obtain ⟨g, hg, h⟩ := hE c t z u
    refine ⟨g - MvPolynomial.C u * substitute c t (RingHom.id R) g F,
      (MvPolynomial.totalDegree_sub ..).trans (max_le_max hg ?_), fun n y hy hz hu ↦ ?_⟩
    · apply (MvPolynomial.totalDegree_mul ..).trans
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact hE' c t g hg
    rw [map_sub, map_mul, MvPolynomial.eval_C, eval_substitute_self]
    exact correction_dvd hy hu (h n y hy hz hu)

/-- Simple roots modulo the modulus at the origin. -/
def SimpleResidues (F : Polynomial (MvPolynomial ι R)) (c : ι → R) (p : R) : Prop :=
  ∀ z : R, p ∣ (fibre F c).eval z → IsCoprime p ((fibre F c).derivative.eval z)

/-- All roots of the same residue on a grid of spacing `t = p ^ (m + 1)`
are represented modulo `t ^ (D + 1)` by one polynomial of bounded degree. -/
theorem exists_residue_approximation (F : Polynomial (MvPolynomial ι R)) (D : ℕ) :
    ∃ E : ℕ, ∀ (c : ι → R) (p : R), SimpleResidues F c p → ∀ (m : ℕ) (t a : R),
      t = p ^ (m + 1) → ∃ g : MvPolynomial ι R, g.totalDegree ≤ E ∧
        ∀ (n : ι → R) (y : R), (fibre F (latticePoint c t n)).eval y = 0 →
          p ∣ y - a → t ^ (D + 1) ∣ MvPolynomial.eval n g - y := by
  obtain ⟨E, hE⟩ := exists_grid_approximation F D
  refine ⟨E, fun c p hs m t a ht ↦ ?_⟩
  by_cases h : ∃ (v : ι → R) (z : R), (fibre F (latticePoint c t v)).eval z = 0 ∧
      p ∣ z - a
  · obtain ⟨v, z, hv, ha⟩ := h
    have hv' := dvd_origin_of_root hv
    have hp : p ∣ t := ht ▸ dvd_pow_self p (Nat.succ_ne_zero m)
    have h₁ := hs z (hp.trans hv')
    have h₂ := h₁.pow_left.of_isCoprime_of_dvd_left (dvd_of_eq ht)
    obtain ⟨r, u, hu⟩ := h₂
    obtain ⟨g, hg, h⟩ := hE c t z u
    refine ⟨g, hg, fun n y hy hay ↦ ?_⟩
    have hyz : p ∣ y - z := by
      have h₀ := dvd_sub hay ha
      rwa [sub_sub_sub_cancel_right] at h₀
    have hz := grid_root_congruence ht hv' h₁ hy hyz
    apply h n y hy hz
    have h₃ : t ∣ 1 - u * (fibre F c).derivative.eval z := by
      rw [← hu, add_sub_cancel_right]
      exact dvd_mul_left _ _
    have h₄ := dvd_sub h₃ (dvd_mul_of_dvd_right (dvd_fibre_derivative_sub F c t n hz) u)
    rwa [mul_sub, sub_sub_sub_cancel_right] at h₄
  refine ⟨0, MvPolynomial.totalDegree_zero.le.trans (Nat.zero_le _), fun n y hy hay ↦ ?_⟩
  exact (h ⟨n, y, hy, hay⟩).elim

end HilbertianFields.IntegralSpecialization
