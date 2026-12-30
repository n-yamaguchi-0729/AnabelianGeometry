/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.RationalSimplePoles
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Differentials.Residues.Construction
public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncGlobalResidueFormula
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncTraceLocalResidueFinitePlaceDivPowEqZero
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncTraceLocalResiduePlaceInftyXPowEqZero
public import Mathlib.Algebra.Polynomial.PartialFractions
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-! # Residues of rational differentials

A linear functional on the rational function field is detected by monomials and
proper prime-power fractions. Apply this test to the restriction of the Weil
functional of dX to the diagonal. The exceptional places of a fraction are
determined by positivity of the order of its denominator.
-/

@[expose] public section

namespace AlgebraicCurve

open Polynomial UniqueFactorizationMonoid RationalFunctionField
open scoped Polynomial
open _root_.AlgebraicCurves.Differentials.Residues.Proofs.RationalSimplePoles.AlgebraicCurve
  (dX dX_ne_zero span_dX_eq_top finitePlace_ne_placeInfty p1PrincipalPartAtom
    ord_placeInfty_p1PrincipalPartAtom ordDifferential_dX_placeInfty_of_perfectField)
open _root_.AlgebraicCurves.Places.Rational.Proofs.FinitePlaceResidueTrace.AlgebraicCurve.P1Tower
  (eq_finitePlace_of_ord_pos)

namespace RationalFunctionField

variable {K : Type*} [Field K]

private theorem vanish (L : RatFunc K →ₗ[K] K)
    (powers : ∀ n : ℕ, L (RatFunc.X ^ n) = 0)
    (proper : ∀ p c : K[X], p.Monic → Irreducible p → c.degree < p.degree →
      ∀ n : ℕ, L (p1PrincipalPartAtom K p c (n + 1)) = 0) (x : RatFunc K) :
    L x = 0 := by
  classical
  have polynomials (q : K[X]) : L (algebraMap K[X] (RatFunc K) q) = 0 := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, ← RatFunc.smul_eq_C_mul, map_smul, powers, smul_zero]
  let s := (normalizedFactors x.denom).toFinset
  let n (p : K[X]) := (normalizedFactors x.denom).count p
  have hd := RatFunc.monic_denom x
  have monic (p : K[X]) (hp : p ∈ s) : p.Monic :=
    ((Polynomial.mem_normalizedFactors_iff hd.ne_zero).mp (Multiset.mem_toFinset.mp hp)).2.1
  have prime (p : K[X]) (hp : p ∈ s) : Irreducible p :=
    irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have cop : Set.Pairwise (s : Set K[X]) IsCoprime := by
    intro p hp q hq h
    apply (prime p hp).coprime_iff_not_dvd.mpr
    exact fun e => h (normalizedFactors_eq_of_dvd x.denom p (Multiset.mem_toFinset.mp hp)
      q (Multiset.mem_toFinset.mp hq) e)
  obtain ⟨q, r, bound, partials⟩ :=
    Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
      (K := RatFunc K) (g := id) (gi := fun p => (algebraMap K[X] (RatFunc K) p)⁻¹)
      x.num monic cop n (fun p hp => inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero
        (monic p hp).ne_zero))
  have denom : ∏ p ∈ s, p ^ n p = x.denom :=
    (Finset.prod_multiset_count (normalizedFactors x.denom)).symm.trans
      ((prod_normalizedFactors_eq hd.ne_zero).trans hd.normalize_eq_self)
  simp only [inv_pow, Finset.prod_inv_distrib, ← map_pow, ← map_prod, denom,
    ← div_eq_mul_inv, RatFunc.num_div_denom] at partials
  rw [partials, map_add, polynomials, zero_add, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  simpa only [p1PrincipalPartAtom, map_pow, div_eq_mul_inv, inv_pow] using
    proper p (r p j) (monic p hp) (prime p hp) (bound p hp j) j.val

variable [PerfectField K] [IsCurveOver K (RatFunc K)]
  [HasCanonicalDivisor (K := K) (F := RatFunc K)]
  [∀ v : Place K (RatFunc K), v.DCoordGenerates] [Nontrivial Ω[(RatFunc K)⁄K]]

private theorem traceSum (x : RatFunc K) :
    ∑ᶠ v, kaehlerResidueTerm (dX K) (diagonalHom K (RatFunc K) x) v = 0 := by
  classical
  let L := (weilOfKaehler K (RatFunc K) (dX_ne_zero K)).comp
    ((diagonalHom K (RatFunc K)).codRestrict (adeleSpace K (RatFunc K)) diagonal_mem_adeleSpace)
  have regular (a : RatFunc K) (v : Place K (RatFunc K)) (hv : v ≠ placeInfty K)
      (ha : a ∈ v.toValuationSubring) :
      kaehlerResidueTerm (dX K) (diagonalHom K (RatFunc K) a) v = 0 := by
    have integral := v.integral_iff_order.mpr (ord_X_nonneg_of_ne_placeInfty K hv)
    exact kaehlerResidueTerm_eq_zero_of_ord_nonneg
      (Or.inr (v.ord_nonneg_of_mem (mul_mem ha (differentialCoeff_D_mem v integral))))
  have eval (u : RatFunc K) : L u =
      ∑ᶠ v, kaehlerResidueTerm (dX K) (diagonalHom K (RatFunc K) u) v := rfl
  rw [← eval]
  refine vanish L ?_ ?_ x
  · intro n
    rw [eval]
    apply finsum_eq_zero_of_forall_eq_zero
    intro v
    by_cases hv : v = placeInfty K
    · subst v
      exact trace_localResidue_placeInfty_X_pow_eq_zero K n
    exact regular _ v hv (pow_mem (v.integral_iff_order.mpr (ord_X_nonneg_of_ne_placeInfty K hv)) n)
  intro p c monic hp hc n
  let a := p1PrincipalPartAtom K p c (n + 1)
  let T := kaehlerResidueTerm (dX K) (diagonalHom K (RatFunc K) a)
  have support : Function.support T ⊆ (↑({finitePlace K hp, placeInfty K} :
      Finset (Place K (RatFunc K))) : Set _) := by
    intro v h
    by_contra outside
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at outside
    have inv : (algebraMap K[X] (RatFunc K) p)⁻¹ ∈ v.toValuationSubring := by
      rw [v.integral_iff_order, v.ord_inv, neg_nonneg]
      exact le_of_not_gt fun pos => outside.1 (eq_finitePlace_of_ord_pos K hp pos)
    apply h
    apply regular a v outside.2
    unfold a p1PrincipalPartAtom
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem (algebraMap_polynomial_mem_of_ne_placeInfty K outside.2 c) (pow_mem inv _)
  rw [eval]
  change ∑ᶠ v, T v = 0
  rw [finsum_eq_finsetSum_of_support_subset _ support,
    Finset.sum_pair (finitePlace_ne_placeInfty hp)]
  cases n with
  | zero =>
    simp only [T, a, kaehlerResidueTerm, diagonalHom_apply, p1PrincipalPartAtom, Nat.zero_add,
      pow_one]
    exact trace_localResidue_finitePlace_add_trace_localResidue_placeInfty_eq_zero K monic hp hc
  | succ n =>
    have finite : T (finitePlace K hp) = 0 :=
      trace_localResidue_finitePlace_div_pow_eq_zero K monic hp hc (m := n + 1 + 1) (by omega)
    rw [finite, zero_add]
    unfold T
    apply kaehlerResidueTerm_eq_zero_of_ord_nonneg
    rw [diagonalHom_apply]
    by_cases hz : a = 0
    · exact Or.inl (by rw [hz, zero_mul])
    have nz : c ≠ 0 := by
      rintro rfl
      exact hz (by simp only [a, p1PrincipalPartAtom, map_zero, zero_div])
    have order : (placeInfty K).ord ((placeInfty K).differentialCoeff (dX K)) = -2 :=
      ordDifferential_dX_placeInfty_of_perfectField K
    right
    rw [(placeInfty K).ord_mul hz ((placeInfty K).differentialCoeff_ne_zero (dX_ne_zero K)),
      order, show (placeInfty K).ord a = _ from
        ord_placeInfty_p1PrincipalPartAtom K hp.ne_zero nz (n + 1 + 1)]
    have small := Polynomial.natDegree_lt_natDegree nz hc
    push_cast
    nlinarith [mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg p.natDegree),
      Int.natCast_nonneg c.natDegree,
      show (c.natDegree : ℤ) < p.natDegree by exact_mod_cast small]

end RationalFunctionField

theorem residueTheorem_ratFunc_of_perfectField
    (K : Type*) [Field K] [PerfectField K]
    [AlgebraicCurve.IsCurveOver K (RatFunc K)]
    [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := RatFunc K)]
    [∀ v : AlgebraicCurve.Place K (RatFunc K), v.DCoordGenerates]
    [Nontrivial Ω[(RatFunc K)⁄K]] :
    AlgebraicCurve.ResidueTheorem K (RatFunc K) := by
  intro ω hω f
  have belongs : ω ∈ Submodule.span (RatFunc K) {dX K} := by
    rw [span_dX_eq_top]
    exact Submodule.mem_top
  obtain ⟨g, rfl⟩ := Submodule.mem_span_singleton.mp belongs
  rw [weilOfKaehler_apply]
  refine Eq.trans (finsum_congr ?_) (traceSum (f * g))
  intro v
  simp only [kaehlerResidueTerm, diagonalHom_apply, Place.differentialCoeff_smul, mul_assoc]

end AlgebraicCurve
