/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Henselian

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Reduction of roots of unity and torsion of principal units

If the order is nonzero in the residue field, roots of unity with the same residue
coincide. Over a Henselian local ring each residual root has a lift.
-/

@[expose] public section

open IsLocalRing Polynomial

private theorem pow_sub_one_derivative_isUnit {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} (hn : (n : ResidueField R) ≠ 0) {a : R} (ha : IsUnit a) :
    IsUnit ((X ^ n - 1 : Polynomial R).derivative.eval a) := by
  have hnUnit : IsUnit (n : R) :=
    (residue_ne_zero_iff_isUnit (n : R)).mp (by simpa only [map_natCast] using hn)
  simpa only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C,
    eval_pow, eval_X] using hnUnit.mul (ha.pow (n - 1))

/-- Roots of `X^n - 1` with equal residues agree if `n` is nonzero in the residue field. -/
theorem IsLocalRing.eq_of_pow_eq_one_of_residue_eq_of_natCast_ne_zero
    {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ} (hn : (n : ResidueField R) ≠ 0)
    {a b : R} (ha : a ^ n = 1) (hb : b ^ n = 1) (hab : residue R a = residue R b) : a = b := by
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  let f : Polynomial R := X ^ n - 1
  have ha' : f.eval a = 0 := by simp only [f, eval_sub, eval_pow, eval_X, eval_one, ha, sub_self]
  have hb' : f.eval b = 0 := by simp only [f, eval_sub, eval_pow, eval_X, eval_one, hb, sub_self]
  have hnonunit : ¬ IsUnit (a - b) := (mem_maximalIdeal (a - b)).mp
    ((residue_eq_zero_iff (a - b)).mp (by rw [map_sub, hab, sub_self]))
  exact eq_of_eval_eq_zero_of_not_isUnit_sub ha' hb' hnonunit
    (pow_sub_one_derivative_isUnit hn (IsUnit.of_pow_eq_one ha hn0))

/-- Roots of `X^n - 1` lift from the residue field of a Henselian local ring when the root
order is nonzero in that field. -/
theorem HenselianRing.exists_pow_eq_one_residue_eq_of_natCast_ne_zero
    {R : Type*} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]
    {n : ℕ} (hn : (n : ResidueField R) ≠ 0)
    {u : ResidueField R} (hu : u ^ n = 1) : ∃ a : R, a ^ n = 1 ∧ residue R a = u := by
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  obtain ⟨a, ha⟩ := residue_surjective u
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, zero_pow hn0] at hu
    exact zero_ne_one hu
  let f : Polynomial R := X ^ n - 1
  have hroot : f.eval a ∈ maximalIdeal R := (residue_eq_zero_iff (f.eval a)).mp (by
    simp only [f, eval_sub, eval_pow, eval_X, eval_one, map_sub, map_pow, map_one, ha, hu,
      sub_self])
  have haUnit := (residue_ne_zero_iff_isUnit a).mp (ha.symm ▸ hu0)
  obtain ⟨z, hz, hza⟩ := HenselianRing.is_henselian f (monic_X_pow_sub_C 1 hn0) a
    hroot ((pow_sub_one_derivative_isUnit hn haUnit).map (residue R))
  have hres := (residue_eq_zero_iff (z - a)).mpr hza
  rw [map_sub, sub_eq_zero] at hres
  refine ⟨z, ?_, hres.trans ha⟩
  simpa only [f, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] using hz

namespace ValuationSubring

universe u

variable {K : Type u} [Field K]

/-- A root of unity of nonzero order is integral in any valuation subring. -/
theorem mem_of_nat_pow_eq_one (A : ValuationSubring K) {x : K} {n : ℕ}
    (hn : n ≠ 0) (hx : x ^ n = 1) : x ∈ A := by
  have h : A.valuation x ^ n = 1 := by rw [← map_pow, hx, map_one]
  exact (A.valuation_le_one_iff x).mp (((pow_eq_one_iff_of_nonneg zero_le hn).mp h).le)

/-- A principal unit killed by an integer nonzero in the residue field is one. -/
theorem principalUnit_eq_one_of_pow_eq_one_of_residue_natCast_ne_zero
    (A : ValuationSubring K) (x : A.principalUnitGroup)
    (n : ℕ) (hn : (n : IsLocalRing.ResidueField A) ≠ 0)
    (hx : x ^ n = 1) : x = 1 := by
  let g : A.principalUnitGroup →* Aˣ :=
    (Units.map (IsLocalRing.residue A).toMonoidHom).ker.subtype.comp
      A.principalUnitGroupEquiv.toMonoidHom
  let a : A := (g x : A)
  have hred : IsLocalRing.residue A a = 1 :=
    congrArg (fun z : (IsLocalRing.ResidueField A)ˣ =>
      (z : IsLocalRing.ResidueField A)) (A.principalUnitGroupEquiv x).property
  have hpow : a ^ n = 1 := by
    have hgpow : (g x) ^ n = 1 := by rw [← map_pow, hx, map_one]
    exact congrArg (fun z : Aˣ => (z : A)) hgpow
  have ha : a = 1 := eq_of_pow_eq_one_of_residue_eq_of_natCast_ne_zero
    hn hpow (one_pow n) (hred.trans (map_one (residue A)).symm)
  apply A.principalUnitGroupEquiv.injective
  rw [map_one]
  apply Subtype.ext
  apply Units.ext
  exact ha

end ValuationSubring
