/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusOneDivisors
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.DoublePencilPoles

/-!
# Functions with two simple poles in genus one

Assign a zero away from the poles. The other zero is the unique
effective representative of the residual degree-one class.
-/

public section

namespace AlgebraicCurve.DoublePencil

open Divisor

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {p q r s : Place K F}

/-- The residual point in the degree-two pencil exists and is unique. -/
theorem existsUnique_partner (hg : genusFF K F = 1) (q r p : Place K F) :
    ∃! s : Place K F, IsPrincipal (pair p s - pair q r) := by
  let D := pair q r - Finsupp.single p 1
  have hd : D.degree = 1 := by
    unfold D
    rw [map_sub, degree_pair,
      degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
    decide
  have he (s) : pair p s - pair q r = Finsupp.single s 1 - D := by
    simp only [D, pair]
    abel
  simp only [he]
  exact existsUnique_place_principal_sub_of_genus_one hg D hd

/-- An imposed point cuts the pencil down to one section up to scalar. -/
theorem ell_pair_sub_point (hg : genusFF K F = 1) (q r p : Place K F) :
    ell (pair q r - Finsupp.single p 1) = 1 := by
  apply ell_eq_one_of_genus_one_degree_one hg
  rw [map_sub, degree_pair, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
    Nat.cast_one, mul_one]
  decide

private theorem ne_partner_of_disjoint (hg : genusFF K F = 1) (hpr : p ≠ r)
    (he : IsPrincipal (pair p s - pair q r)) : s ≠ q := by
  intro heq
  subst s
  apply hpr
  apply eq_of_single_sub_single_principal_of_genus_one hg
  rw [pair, pair, add_comm (Finsupp.single q 1), add_sub_add_right_eq_sub] at he
  exact he

/-- Distinct prescribed poles and one zero define a double pencil. -/
theorem exists_coordinate (hg : genusFF K F = 1) (hqr : q ≠ r)
    (hpq : p ≠ q) (hpr : p ≠ r) :
    ∃ x : F, SplitPoles x q r ∧ p.HasValue x 0 := by
  obtain ⟨s, hs, _⟩ := existsUnique_partner hg q r p
  have hsq : s ≠ q := ne_partner_of_disjoint hg hpr hs
  have hsr : s ≠ r := ne_partner_of_disjoint hg hpq (by rw [pair_comm r q]; exact hs)
  obtain ⟨x, _, hx⟩ := hs
  refine ⟨x, ⟨hqr, ?_⟩, ?_⟩
  · intro v
    rw [← hx, sub_apply]
    have hu : 0 ≤ pair q r v := pair_nonneg q r v
    have hv : 0 ≤ pair p s v := pair_nonneg p s v
    suffices pair q r v = 0 ∨ pair p s v = 0 by omega
    by_cases he : v = q
    · subst v
      right
      rw [pair, add_apply, Finsupp.single_eq_of_ne hpq.symm,
        Finsupp.single_eq_of_ne hsq.symm, add_zero]
    by_cases he' : v = r
    · subst v
      right
      rw [pair, add_apply, Finsupp.single_eq_of_ne hpr.symm,
        Finsupp.single_eq_of_ne hsr.symm, add_zero]
    left
    rw [pair, add_apply, Finsupp.single_eq_of_ne he, Finsupp.single_eq_of_ne he', add_zero]
  · rw [Place.hasValue_iff_vanishesAt_sub, map_zero, sub_zero, Place.vanishesAt_iff]
    right
    have h : 0 ≤ Finsupp.single s (1 : ℤ) p :=
      (Finsupp.single_nonneg.mpr zero_le_one : 0 ≤ Finsupp.single s (1 : ℤ)) p
    rw [← hx, sub_apply, pair, pair, add_apply, add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq, Finsupp.single_eq_of_ne hpr]
    omega

end AlgebraicCurve.DoublePencil
