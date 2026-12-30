/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# A quadratic Hilbert family valid in every characteristic

The family `X² + X - T` is irreducible over the rational function
field by a degree argument. The coefficient of `X` ensures that
every irreducible specialization is separable, including in
characteristic two.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The quadratic family used for separable extensions. -/
noncomputable def quadraticFamily (a : R) : R[X] := X ^ 2 + (X - C a)

/-- The family commutes with change of coefficients. -/
theorem quadraticFamily_map (f : R →+* S) (a : R) :
    (quadraticFamily a).map f = quadraticFamily (f a) := by
  rw [quadraticFamily, quadraticFamily, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_sub, map_X, map_C]

/-- The leading coefficient is independent of the parameter. -/
theorem quadraticFamily_monic [Nontrivial R] (a : R) : (quadraticFamily a).Monic := by
  apply monic_X_pow_add
  rw [degree_X_sub_C]
  exact_mod_cast (show (1 : ℕ) < 2 by decide)

/-- Every specialization has degree two. -/
theorem quadraticFamily_natDegree [Nontrivial R] (a : R) : (quadraticFamily a).natDegree = 2 := by
  rw [quadraticFamily, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_sub_C, natDegree_X_pow]
  decide

/-- An irreducible member is separable in arbitrary characteristic. -/
theorem quadraticFamily_separable {K : Type*} [Field K] {a : K}
    (h : Irreducible (quadraticFamily a)) : (quadraticFamily a).Separable := by
  apply (separable_iff_derivative_ne_zero h).mpr
  intro he
  have hc : (derivative (quadraticFamily a)).coeff 0 = 1 := by
    rw [coeff_derivative, quadraticFamily, coeff_add, coeff_sub, coeff_X_pow, coeff_C_succ,
      Nat.cast_zero, Nat.zero_add, zero_add, mul_one, ite_eq_right (by decide), zero_add, sub_zero]
    exact coeff_X_one
  rw [he, coeff_zero] at hc
  exact zero_ne_one hc

private theorem square_add_self_ne_X {K ι : Type*} [Field K] (i : ι)
    (r : MvPolynomial ι K) : r ^ 2 + r ≠ MvPolynomial.X i := by
  intro he
  have hr : r ≠ 0 := by
    rintro rfl
    rw [sq, mul_zero, zero_add] at he
    exact MvPolynomial.X_ne_zero i he.symm
  have hd : (r ^ 2).totalDegree = r.totalDegree + r.totalDegree := by
    rw [sq, MvPolynomial.totalDegree_mul_of_isDomain hr hr]
  have hu := MvPolynomial.totalDegree_add (r ^ 2) r
  rw [he, MvPolynomial.totalDegree_X] at hu
  have hl : r.totalDegree < (r ^ 2).totalDegree := by omega
  have hn := MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hl
  rw [he, MvPolynomial.totalDegree_X] at hn
  omega

/-- The generic polynomial is irreducible over the rational function field. -/
theorem quadraticFamily_irreducible (K ι : Type*) [Field K] (i : ι) :
    Irreducible ((quadraticFamily (MvPolynomial.X i)).map
      (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))) := by
  have hm := quadraticFamily_monic (MvPolynomial.X (R := K) i)
  apply hm.isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp
  have hd := quadraticFamily_natDegree (MvPolynomial.X (R := K) i)
  apply (hm.irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge
    (hd.le.trans (by decide))).mpr
  apply (roots_eq_zero_iff_not_isRoot hm.ne_zero).mpr
  intro r h
  rw [IsRoot.def, quadraticFamily, eval_add, eval_pow, eval_X, eval_sub, eval_X, eval_C,
    ← add_sub_assoc] at h
  exact square_add_self_ne_X i r (sub_eq_zero.mp h)

end HilbertianFields
