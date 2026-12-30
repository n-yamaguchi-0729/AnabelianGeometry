/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncPrincipalDegreeEqZero
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.Rational.Classification

import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllAddEqOrd

/-!
# Sections of divisors on the rational line

The polynomial inclusion identifies sections with a bounded pole at infinity
by taking the inverse image and checking the range separately. Subtracting
the degree at infinity reduces arbitrary divisors to that calculation.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Rational.Proofs.RationalFunctionField_ell_sub_ell_eq_genus_zero
attribute [-instance] AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none

open Polynomial IsDedekindDomain WithZero AlgebraicCurve AlgebraicCurve.RationalFunctionField

universe u v

namespace RRSol

section principal

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open AlgebraicCurves.Cohomology in
theorem lSpace_add_map_mulLeft {D P : Divisor K F} {f : F} (hf : f ≠ 0)
    (hP : ∀ v : Place K F, P v = v.ord f) :
    (LSpace (D + P)).map (LinearMap.mulLeft K f) = LSpace D :=
  RiemannRoch.Proofs.Ell_add_of_forall_eq_ord.RRSol.lSpace_add_map_mulLeft
    hf hP

theorem ell_add_of_forall_eq_ord {D P : Divisor K F} {f : F} (hf : f ≠ 0)
    (hP : ∀ v : Place K F, P v = v.ord f) : ell (D + P) = ell D :=
  AlgebraicCurve.ell_add_of_forall_eq_ord D hf hP

end principal

namespace RationalFunctionField

variable (K : Type u) [Field K]

/-- The polynomial algebra map with scalars restricted to the ground field. -/
noncomputable def polyIncl : K[X] →ₗ[K] RatFunc K :=
  (Algebra.linearMap K[X] (RatFunc K)).restrictScalars K

@[scoped simp] theorem polyIncl_apply (q : K[X]) : polyIncl K q = algebraMap K[X] (RatFunc K) q :=
  rfl

variable [DecidableEq (RatFunc K)]

private theorem infinityMultiple (n : ℤ) :
    n • Finsupp.single (placeInfty K) (1 : ℤ) = Finsupp.single (placeInfty K) n := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem smul_single_placeInfty_apply_ofHeightOneSpectrum (n : ℤ) (w : HeightOneSpectrum K[X]) :
    (n • Finsupp.single (placeInfty K) (1 : ℤ)) (Place.ofHeightOneSpectrum w) = 0 := by
  rw [infinityMultiple]
  exact Finsupp.single_eq_of_ne (placeInfty_ne_ofHeightOneSpectrum K w).symm

@[scoped simp] theorem smul_single_placeInfty_apply_placeInfty (n : ℤ) :
    (n • Finsupp.single (placeInfty K) (1 : ℤ)) (placeInfty K) = n := by
  rw [infinityMultiple, Finsupp.single_eq_same]

theorem algebraMap_mem_lSpace_smul_single_placeInfty_iff (n : ℤ) {q : K[X]} (hq : q ≠ 0) :
    algebraMap K[X] (RatFunc K) q ∈ LSpace (n • Finsupp.single (placeInfty K) (1 : ℤ)) ↔
      (q.natDegree : ℤ) ≤ n := by
  rw [mem_lSpace_iff_ord, or_iff_right (RatFunc.algebraMap_ne_zero hq)]
  constructor
  · intro bound
    specialize bound (placeInfty K)
    rwa [smul_single_placeInfty_apply_placeInfty, ord_placeInfty_algebraMap hq,
      neg_le_neg_iff] at bound
  · intro degree w
    by_cases atInfinity : w = placeInfty K
    · rw [atInfinity, smul_single_placeInfty_apply_placeInfty, ord_placeInfty_algebraMap hq]
      exact neg_le_neg degree
    rw [infinityMultiple, Finsupp.single_eq_of_ne atInfinity, neg_zero]
    exact w.ord_nonneg_of_mem (algebraMap_polynomial_mem_of_ne_placeInfty K atInfinity q)

omit [DecidableEq (RatFunc K)] in
theorem exists_eq_algebraMap_of_forall_ord_nonneg {g : RatFunc K} (hg : g ≠ 0)
    (h : ∀ w : HeightOneSpectrum K[X], 0 ≤ (Place.ofHeightOneSpectrum (K := K) w).ord g) :
    ∃ q : K[X], algebraMap K[X] (RatFunc K) q = g := by
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := K[X]) (RatFunc K) g ?_
  intro w
  let v : Place K (RatFunc K) := Place.ofHeightOneSpectrum w
  apply (Place.isEquiv_adicValuation_ofHeightOneSpectrum (K := K)
    (F := RatFunc K) w).le_one_iff_le_one.mpr
  exact v.mem_iff_adicValuation_le_one.mp ((v.mem_iff_ord_nonneg hg).mpr (h w))

private theorem polynomialsAtInfinity (n : ℤ) :
    (LSpace (n • Finsupp.single (placeInfty K) (1 : ℤ))).comap (polyIncl K) =
      Polynomial.degreeLT K (n + 1).toNat := by
  ext q
  rcases eq_or_ne q 0 with rfl | nz
  · exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [Submodule.mem_comap, polyIncl_apply, algebraMap_mem_lSpace_smul_single_placeInfty_iff K n nz,
    Polynomial.mem_degreeLT, ← Polynomial.natDegree_lt_iff_degree_lt nz, Int.lt_toNat]
  omega

theorem lSpace_smul_single_placeInfty (n : ℤ) :
    LSpace (n • Finsupp.single (placeInfty K) (1 : ℤ)) =
      (Polynomial.degreeLT K (n + 1).toNat).map (polyIncl K) := by
  have contained : LSpace (n • Finsupp.single (placeInfty K) (1 : ℤ)) ≤
      LinearMap.range (polyIncl K) := by
    intro g hg
    by_cases zero : g = 0
    · rw [zero]
      exact Submodule.zero_mem _
    have orders := (mem_lSpace_iff_ord.mp hg).resolve_left zero
    refine exists_eq_algebraMap_of_forall_ord_nonneg K zero ?_
    intro w
    specialize orders (Place.ofHeightOneSpectrum w)
    rwa [smul_single_placeInfty_apply_ofHeightOneSpectrum, neg_zero] at orders
  rw [← polynomialsAtInfinity, Submodule.map_comap_eq_self contained]

theorem ell_smul_single_placeInfty (n : ℤ) :
    ell (n • Finsupp.single (placeInfty K) (1 : ℤ)) = (n + 1).toNat := by
  let e := (Submodule.equivMapOfInjective (polyIncl K) (RatFunc.algebraMap_injective K)
    (Polynomial.degreeLT K (n + 1).toNat)).symm.trans (Polynomial.degreeLTEquiv K _)
  rw [ell, lSpace_smul_single_placeInfty, e.finrank_eq, Module.finrank_fin_fun]

open _root_.AlgebraicCurves.Places.Rational.Proofs in
open RationalFunctionField_isPrincipal_of_degree_eq_zero in
omit [DecidableEq (RatFunc K)] in
theorem ell_eq_max (D : Divisor K (RatFunc K)) :
    (ell D : ℤ) = max (Divisor.degree D + 1) 0 := by
  classical
  obtain ⟨f, hf, orders⟩ := Divisor.mem_principal.mp
    (AlgebraicCurve.RationalFunctionField.W2B.principalCorrection D)
  have shift := AlgebraicCurve.ell_add_of_forall_eq_ord
    (Finsupp.single (placeInfty K) (Divisor.degree D)) hf orders
  rw [add_comm, sub_add_cancel, ← infinityMultiple, ell_smul_single_placeInfty] at shift
  rw [shift, Int.toNat_eq_max]

theorem ell_sub_ell_eq_genus_zero (D : Divisor K (RatFunc K)) :
    (ell D : ℤ) - ell ((-2 : ℤ) • Finsupp.single (placeInfty K) (1 : ℤ) - D) =
      Divisor.degree D + 1 - ((0 : ℕ) : ℤ) := by
  rw [ell_eq_max, ell_eq_max, map_sub, map_zsmul, Divisor.degree_single, deg_placeInfty,
    Nat.cast_one, mul_one, smul_eq_mul, mul_one, Nat.cast_zero]
  omega

end RationalFunctionField

end RRSol

theorem _root_.AlgebraicCurve.RationalFunctionField.ell_sub_ell_eq_genus_zero
    (K : Type u) [Field K] [DecidableEq (RatFunc K)] (D : Divisor K (RatFunc K)) :
    (ell D : ℤ) - ell ((-2 : ℤ) • Finsupp.single (placeInfty K) (1 : ℤ) - D) =
      Divisor.degree D + 1 - ((0 : ℕ) : ℤ) :=
  RRSol.RationalFunctionField.ell_sub_ell_eq_genus_zero K D
end AlgebraicCurves.Places.Rational.Proofs.RationalFunctionField_ell_sub_ell_eq_genus_zero
end ProofImplementation

attribute [-instance]
  AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
   AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
