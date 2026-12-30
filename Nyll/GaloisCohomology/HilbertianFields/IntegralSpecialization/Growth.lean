/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Affine
public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Height

/-!
# Uniform growth in the spacing of a grid

The grid index can affect the multiplicative constant but the exponent
depends only on the given polynomials.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

open Polynomial

variable {ι : Type} {R : Type*} [CommRing R]

private theorem sum_bound {A B t a b d e : ℕ} (ht : 1 ≤ t)
    (ha : a ≤ A * t ^ d) (hb : b ≤ B * t ^ e) :
    a + b ≤ (A + B) * t ^ max d e := by
  rw [add_mul]
  exact Nat.add_le_add
    (ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (le_max_left _ _))))
    (hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (le_max_right _ _))))

variable (v : AbsoluteValue R ℕ)

private theorem lattice_bound (c n : ι → R) (i : ι) (t : R) (ht : t ≠ 0) :
    v (latticePoint c t n i) ≤ (v (c i) + v (n i)) * v t := by
  apply (v.add_le (c i) (t * n i)).trans
  rw [map_mul, mul_comm (v t), add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (v.pos ht)) _

/-- Growth of a polynomial in the spacing, with exponent independent
of the grid index. -/
theorem exists_grid_growth (a : MvPolynomial ι R) (c : ι → R) :
    ∃ D : ℕ, ∀ n : ι → R, ∃ A : ℕ, ∀ t : R, t ≠ 0 →
      v (MvPolynomial.eval (latticePoint c t n) a) ≤ A * v t ^ D := by
  induction a using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun _ ↦ ⟨v a, fun t _ ↦ ?_⟩⟩
    rw [MvPolynomial.eval_C, pow_zero, mul_one]
  | add a b ha hb =>
    obtain ⟨d, hd⟩ := ha
    obtain ⟨e, he⟩ := hb
    refine ⟨max d e, fun n ↦ ?_⟩
    obtain ⟨A, h⟩ := hd n
    obtain ⟨B, h'⟩ := he n
    refine ⟨A + B, fun t ht ↦ ?_⟩
    rw [map_add]
    exact (v.add_le ..).trans (sum_bound (v.pos ht) (h t ht) (h' t ht))
  | mul_X a i ha =>
    obtain ⟨d, hd⟩ := ha
    refine ⟨d + 1, fun n ↦ ?_⟩
    obtain ⟨A, h⟩ := hd n
    refine ⟨A * (v (c i) + v (n i)), fun t ht ↦ ?_⟩
    rw [map_mul, MvPolynomial.eval_X, map_mul, pow_succ, mul_mul_mul_comm A]
    exact Nat.mul_le_mul (h t ht) (lattice_bound v c n i t ht)

/-- A simultaneous growth bound for a finite sum of absolute values. -/
theorem exists_sum_grid_growth {α : Type*} (s : Finset α) (a : α → MvPolynomial ι R)
    (c : ι → R) :
    ∃ D : ℕ, ∀ n : ι → R, ∃ A : ℕ, ∀ t : R, t ≠ 0 →
      ∑ i ∈ s, v (MvPolynomial.eval (latticePoint c t n) (a i)) ≤ A * v t ^ D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ ↦ ⟨0, fun t _ ↦ ?_⟩⟩
    rw [Finset.sum_empty, zero_mul]
  | @insert i s hi ih =>
    obtain ⟨d, hd⟩ := exists_grid_growth v (a i) c
    obtain ⟨e, he⟩ := ih
    refine ⟨max d e, fun n ↦ ?_⟩
    obtain ⟨A, h⟩ := hd n
    obtain ⟨B, h'⟩ := he n
    refine ⟨A + B, fun t ht ↦ ?_⟩
    rw [Finset.sum_insert hi]
    exact sum_bound (v.pos ht) (h t ht) (h' t ht)

end HilbertianFields.IntegralSpecialization
