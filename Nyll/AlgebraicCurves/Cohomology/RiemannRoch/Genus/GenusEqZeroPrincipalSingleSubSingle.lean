/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF

/-! # Principal differences of points in genus zero -/

public section

namespace AlgebraicCurve

universe u v

theorem genus_eq_zero_of_isPrincipal_single_sub_single {K : Type*} {F :
  Type*} [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)] [∀ v : Place K F, v.DCoordGenerates]
    (hRR : FunctionFieldRiemannRoch K F) (hC : ConstantsAreBase K F)
    {P Q : Place K F} (hPQ : P ≠ Q) (hQ : Q.deg = 1)
    (h : Divisor.IsPrincipal (Finsupp.single P 1 - Finsupp.single Q 1)) :
    genus K F = 0 := by
  obtain ⟨f, nz, orders⟩ := h
  have : Module.Finite K (LSpace (0 : Divisor K F)) := Module.finite_of_finrank_pos
    (show 0 < ell (0 : Divisor K F) by rw [ell_zero_eq_one_of_constantsAreBase hC]; decide)
  let D (n : ℕ) : Divisor K F := Finsupp.single Q (n : ℤ)
  have strict (n : ℕ) : LSpace (D n) < LSpace (D (n + 1)) := by
    have grow : D n ≤ D (n + 1) := by
      intro v
      unfold D
      by_cases eq : v = Q
      · subst v
        rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
        omega
      rw [Finsupp.single_eq_of_ne eq, Finsupp.single_eq_of_ne eq]
    have power (v : Place K F) :
        v.ord (f ^ (n + 1)) = ((n + 1 : ℕ) : ℤ) *
          (Finsupp.single P 1 v - Finsupp.single Q 1 v) := by
      rw [← zpow_natCast, Place.ord_zpow, ← orders, sub_apply]
    have member : f ^ (n + 1) ∈ LSpace (D (n + 1)) := by
      refine mem_lSpace_iff_ord.mpr (.inr fun v => ?_)
      rw [power, mul_sub]
      have effective : 0 ≤ Finsupp.single P (1 : ℤ) v :=
        (Finsupp.single_nonneg.mpr zero_le_one : 0 ≤ Finsupp.single P (1 : ℤ)) v
      have nonnegative := mul_nonneg (Int.natCast_nonneg (n + 1)) effective
      unfold D
      by_cases eq : v = Q
      · subst v
        rw [Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one]
        omega
      rw [Finsupp.single_eq_of_ne eq, Finsupp.single_eq_of_ne eq, mul_zero]
      omega
    refine lt_of_le_not_ge (lSpace_mono grow) (fun rev => ?_)
    have bad := (mem_lSpace_iff_ord.mp (rev member)).resolve_left (pow_ne_zero _ nz) Q
    unfold D at bad
    rw [power, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hPQ.symm,
      Finsupp.single_eq_same, zero_sub, mul_neg, mul_one] at bad
    omega
  have lower (n : ℕ) : n + 1 ≤ ell (D n) := by
    induction n with
    | zero =>
      have eq : D 0 = 0 := by unfold D; rw [Nat.cast_zero, Finsupp.single_zero]
      rw [eq, ell_zero_eq_one_of_constantsAreBase hC]
    | succ n ih =>
      have := finiteDimensional_lSpace (D (n + 1))
      have step : ell (D n) < ell (D (n + 1)) := Submodule.finrank_lt_finrank_of_lt (strict n)
      omega
  obtain ⟨ω, nonzero⟩ := exists_ne (0 : KaehlerDifferential K F)
  let n := 2 * genus K F
  have degree : (D n).degree = n := by
    unfold D
    rw [Divisor.degree_single, hQ, Nat.cast_one, mul_one]
  have rank := ell_of_canonical_formula (hRR nonzero) (D n) (by rw [degree]; unfold n; omega)
  have := lower n
  omega

end AlgebraicCurve
