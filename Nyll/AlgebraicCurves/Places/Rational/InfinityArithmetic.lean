/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.RatFunc.Valuation
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.ValuationRings.OrdEqNegLogValuationSubringEq
public import Mathlib.Util.WithWeakNamespace
public import Lean.Elab.Tactic.Omega
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
import Nyll.AlgebraicCurves.Places.RingEquiv
import Nyll.SchemeTheory.FunctionFields.RatFuncAlgEquivApplyXEqMoebius
import StacksFrontier.NumberTheory.Adeles.GlobalFunctionField.DedekindPlaces

/-!
# Arithmetic at the infinite place of a rational function field

The normalized valuation gives the order at infinity. Coordinate inversion identifies its
residue field with that of the finite point at zero.
-/

@[expose] public section

namespace AlgebraicCurve.RationalFunctionField

open IsDedekindDomain Polynomial WithZero
open scoped Polynomial

private theorem adicValuation_placeInfty_eq (K : Type*) [Field K] [DecidableEq (RatFunc K)] :
    (placeInfty K).adicValuation = RatFunc.inftyValuation K := by
  have hsurj : Function.Surjective (RatFunc.inftyValuation K) := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, map_zero _⟩
    · exact ⟨RatFunc.X ^ log a, (RatFunc.inftyValuation.X_zpow K (log a)).trans (exp_log ha)⟩
  exact Valuation.eq_of_valuationSubring_eq_of_surjective
    ((placeInfty K).adicValuation_valuationSubring.trans (placeInfty_toValuationSubring K))
    ((placeInfty K).heightOneSpectrum.valuation_surjective _) hsurj

theorem ord_placeInfty {K : Type*} [Field K] [DecidableEq (RatFunc K)] {f : RatFunc K}
    (hf : f ≠ 0) : (placeInfty K).ord f = -f.intDegree := by
  rw [Place.ord, adicValuation_placeInfty_eq K, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation_of_ne_zero K hf, log_exp]

private theorem eq_placeInfty_of_not_finite {K : Type*} [Field K] [DecidableEq (RatFunc K)]
    (v : Place K (RatFunc K)) (hv : ∀ w : HeightOneSpectrum K[X], v ≠ Place.ofHeightOneSpectrum w) :
    v = placeInfty K :=
  (eq_ofHeightOneSpectrum_or_eq_placeInfty v).resolve_left fun ⟨w, h⟩ => hv w h

theorem ord_eq_neg_intDegree_of_forall_ne_ofHeightOneSpectrum {K : Type*} [Field K]
    (v : Place K (RatFunc K)) (hv : ∀ w : HeightOneSpectrum K[X], v ≠ Place.ofHeightOneSpectrum w)
    {f : RatFunc K} (hf : f ≠ 0) : v.ord f = -f.intDegree := by
  classical
  rw [eq_placeInfty_of_not_finite v hv]
  exact ord_placeInfty hf

theorem ord_placeInfty_X (K : Type*) [Field K] [DecidableEq (RatFunc K)] :
    (placeInfty K).ord (RatFunc.X : RatFunc K) = -1 :=
  (ord_placeInfty RatFunc.X_ne_zero).trans (congrArg Neg.neg RatFunc.intDegree_X)

theorem ord_placeInfty_algebraMap {K : Type*} [Field K] [DecidableEq (RatFunc K)]
    {q : Polynomial K} (hq : q ≠ 0) :
    (placeInfty K).ord (algebraMap (Polynomial K) (RatFunc K) q) = -(q.natDegree : ℤ) :=
  (ord_placeInfty (RatFunc.algebraMap_ne_zero hq)).trans
    (congrArg Neg.neg (RatFunc.intDegree_polynomial (p := q)))

theorem algebraMap_polynomial_mem_of_ne_placeInfty (K : Type*) [Field K]
    [DecidableEq (RatFunc K)] {u : Place K (RatFunc K)} (hu : u ≠ placeInfty K) (q : Polynomial K) :
    algebraMap (Polynomial K) (RatFunc K) q ∈ u.toValuationSubring := by
  obtain ⟨w, hw⟩ := (eq_ofHeightOneSpectrum_or_eq_placeInfty u).resolve_right hu
  exact hw.symm ▸ algebraMap_mem_ofHeightOneSpectrum K w q

theorem ord_X_nonneg_of_ne_placeInfty (K : Type*) [Field K] [DecidableEq (RatFunc K)]
    {u : Place K (RatFunc K)} (hu : u ≠ placeInfty K) :
    0 ≤ u.ord (RatFunc.X : RatFunc K) :=
  RatFunc.algebraMap_X (K := K) ▸
    u.ord_nonneg_of_mem (algebraMap_polynomial_mem_of_ne_placeInfty K hu X)

theorem eq_placeInfty_of_ord_X_neg {K : Type*} [Field K] [DecidableEq (RatFunc K)]
    (v : Place K (RatFunc K)) (hv : v.ord (RatFunc.X : RatFunc K) < 0) : v = placeInfty K :=
  (eq_or_ne v (placeInfty K)).resolve_right fun h =>
    (not_lt_of_ge (ord_X_nonneg_of_ne_placeInfty K h)) hv

/-- Coordinate inversion transports the finite origin to infinity and preserves residue degree. -/
theorem deg_placeInfty (K : Type*) [Field K] [DecidableEq (RatFunc K)] :
    (placeInfty K).deg = 1 := by
  obtain ⟨e, he⟩ := RatFunc.exists_algEquiv_apply_X_eq_moebius (0 : K) 1 1 0 (by norm_num)
  have heX : e RatFunc.X = (RatFunc.X : RatFunc K)⁻¹ := by
    rw [he, map_zero, map_one, zero_mul, zero_add, one_mul, add_zero, one_div]
  let origin := placeOfPoint K (0 : K)
  have horigin : origin.ord (RatFunc.X : RatFunc K) = 1 := by
    have h := ord_placeOfPoint_algebraMap (K := K) 0 (X_sub_C_ne_zero (0 : K))
    rw [Polynomial.rootMultiplicity_X_sub_C_self, Nat.cast_one, map_zero, sub_zero,
      RatFunc.algebraMap_X] at h
    exact h
  let v := Place.congrRingEquiv e.symm.toRingEquiv (fun a => e.symm.commutes a) origin
  have horder : v.ord (RatFunc.X : RatFunc K) = -1 := by
    have h := Place.ord_congrRingEquiv e.symm.toRingEquiv (fun a => e.symm.commutes a)
      origin (e RatFunc.X)
    rw [show e.symm.toRingEquiv (e RatFunc.X) = RatFunc.X from e.symm_apply_apply _,
      heX, Place.ord_inv, horigin] at h
    exact h
  have hv := eq_placeInfty_of_ord_X_neg v (horder ▸ (by norm_num : (-1 : ℤ) < 0))
  rw [← hv]
  exact (Place.deg_congrRingEquiv e.symm.toRingEquiv (fun a => e.symm.commutes a) origin).trans
    (deg_placeOfPoint K 0)

theorem deg_eq_one_of_forall_ne_ofHeightOneSpectrum {K : Type*} [Field K]
    (v : Place K (RatFunc K)) (hv : ∀ w : HeightOneSpectrum K[X], v ≠ Place.ofHeightOneSpectrum w) :
    v.deg = 1 := by
  classical
  rw [eq_placeInfty_of_not_finite v hv, deg_placeInfty]

/-- A rational function evaluates to the constant with the same residue at infinity. -/
theorem evalAt_placeInfty_eq (K : Type*) [Field K] [DecidableEq (RatFunc K)]
    {f : RatFunc K} {c : K} (h : f - algebraMap K (RatFunc K) c = 0 ∨
      (f - algebraMap K (RatFunc K) c).intDegree < 0) : (placeInfty K).evalAt f = c := by
  let v := placeInfty K
  let g := f - algebraMap K (RatFunc K) c
  have hg : v.adicValuation g < 1 := by
    rcases eq_or_ne g 0 with hz | hnz
    · rw [hz, map_zero]
      exact zero_lt_one
    · have hdeg : g.intDegree < 0 := h.resolve_left hnz
      rw [adicValuation_placeInfty_eq K, RatFunc.inftyValuation_apply,
        RatFunc.inftyValuation_of_ne_zero K hnz]
      exact exp_lt_exp.mpr hdeg
  let a : v.toValuationSubring := ⟨g, (v.mem_iff_adicValuation_le_one).mpr hg.le⟩
  have ha : IsLocalRing.residue v.toValuationSubring a = 0 :=
    (IsLocalRing.residue_eq_zero_iff a).mpr ((v.mem_maximalIdeal_iff_adicValuation_lt_one a).mpr hg)
  let b : v.toValuationSubring := a + algebraMap K v.toValuationSubring c
  have hb : (b : RatFunc K) = f := sub_add_cancel f (algebraMap K (RatFunc K) c)
  have hbmem : f ∈ v.toValuationSubring := hb ▸ b.property
  change v.evalAt f = c
  rw [v.evalAt_of_mem hbmem]
  have hb' : (⟨f, hbmem⟩ : v.toValuationSubring) = b := Subtype.ext hb.symm
  rw [hb', show b = a + algebraMap K v.toValuationSubring c from rfl,
    map_add, ha, zero_add, ← IsLocalRing.ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply,
    v.residueInv_algebraMap]

/-- A nonzero rational function with order zero at every place is a nonzero constant. -/
theorem exists_algebraMap_of_forall_ord_eq_zero {K : Type*} [Field K] {g : RatFunc K}
    (hg : g ≠ 0) (h : ∀ v : Place K (RatFunc K), v.ord g = 0) :
    ∃ c : K, c ≠ 0 ∧ g = algebraMap K (RatFunc K) c := by
  classical
  have hnum := RatFunc.num_ne_zero hg
  have hden := g.denom_ne_zero
  have hdenF := RatFunc.algebraMap_ne_zero hden
  have hmul := (div_eq_iff hdenF).mp g.num_div_denom
  have hunit : IsUnit g.denom := by
    by_contra hn
    obtain ⟨p, -, hp, hdvd⟩ := Polynomial.exists_monic_irreducible_factor g.denom hn
    let v := finitePlace K hp
    have hq := (ord_finitePlace_ne_zero_iff K hp hden).mpr hdvd
    have hpnum : ¬p ∣ g.num :=
      fun hd => hp.not_isUnit (g.isCoprime_num_denom.isUnit_of_dvd' hd hdvd)
    have hpzero : v.ord (algebraMap K[X] (RatFunc K) g.num) = 0 :=
      not_ne_iff.mp (fun hnz => hpnum ((ord_finitePlace_ne_zero_iff K hp hnum).mp hnz))
    have hm := v.ord_mul hg hdenF
    rw [← hmul, hpzero, h v, zero_add] at hm
    exact hq hm.symm
  have hdd : g.denom.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hden1 : g.denom = 1 := by
    have hc : g.denom.coeff 0 = 1 := by
      rw [← hdd]
      exact g.monic_denom.leadingCoeff
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdd, hc, Polynomial.C_1]
  have hnd : g.num.natDegree = 0 := by
    have hi := h (placeInfty K)
    rw [ord_placeInfty hg, RatFunc.intDegree, hdd, Nat.cast_zero, sub_zero, neg_eq_zero] at hi
    exact Int.ofNat_eq_zero.mp hi
  have heq : g = algebraMap K (RatFunc K) (g.num.coeff 0) := calc
    g = algebraMap K[X] (RatFunc K) g.num :=
      g.num_div_denom.symm.trans (by rw [hden1, map_one, div_one])
    _ = algebraMap K[X] (RatFunc K) (Polynomial.C (g.num.coeff 0)) :=
      congrArg (algebraMap K[X] (RatFunc K)) (Polynomial.eq_C_of_natDegree_eq_zero hnd)
    _ = _ := by rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  exact ⟨g.num.coeff 0, fun hc => hg (heq.trans (hc ▸ map_zero _)), heq⟩

/-- A finite place has the degree of its irreducible polynomial, and infinity has degree one. -/
theorem deg_ne_zero {K : Type*} [Field K] (v : Place K (RatFunc K)) : v.deg ≠ 0 := by
  classical
  rcases eq_ofHeightOneSpectrum_or_eq_placeInfty v with ⟨w, rfl⟩ | rfl
  · obtain ⟨p, hp, hw⟩ := exists_irreducible_span K w
    exact (deg_ofHeightOneSpectrum K hw).trans_ne hp.natDegree_pos.ne'
  · exact (deg_placeInfty K).trans_ne Nat.one_ne_zero

theorem deg_eq_one_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K]
    (v : Place K (RatFunc K)) : v.deg = 1 := by
  classical
  rcases eq_placeOfPoint_or_eq_placeInfty K v with ⟨a, rfl⟩ | rfl
  · exact deg_placeOfPoint K a
  · exact deg_placeInfty K

end AlgebraicCurve.RationalFunctionField

namespace AlgebraicCurves.Places.Rational.Proofs
namespace RationalFunctionField_deg_eq_one_of_forall_ne_ofHeightOneSpectrum
namespace AlgebraicCurve.RationalFunctionField.WFg

open _root_.AlgebraicCurve _root_.AlgebraicCurve.RationalFunctionField WithZero

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]

theorem exists_sub_algebraMap_intDegree_neg {x : RatFunc K}
    (hx : RatFunc.inftyValuation K x ≤ 1) :
    ∃ c : K, x - algebraMap K (RatFunc K) c = 0 ∨
      (x - algebraMap K (RatFunc K) c).intDegree < 0 := by
  let u := placeInfty K
  have hx' : x ∈ u.toValuationSubring :=
    (Valuation.mem_valuationSubring_iff _ _).mpr hx
  obtain ⟨c, hc⟩ := u.exists_sub_algebraMap_mem_maximalIdeal (deg_placeInfty K) ⟨x, hx'⟩
  refine ⟨c, ?_⟩
  rcases eq_or_ne (x - algebraMap K (RatFunc K) c) 0 with hz | hnz
  · exact Or.inl hz
  have hlt := (u.mem_maximalIdeal_iff_adicValuation_lt_one _).mp hc
  change u.adicValuation (x - algebraMap K (RatFunc K) c) < 1 at hlt
  rw [adicValuation_placeInfty_eq K, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation_of_ne_zero K hnz] at hlt
  exact Or.inr (exp_lt_exp.mp hlt)

end AlgebraicCurve.RationalFunctionField.WFg
end RationalFunctionField_deg_eq_one_of_forall_ne_ofHeightOneSpectrum
end AlgebraicCurves.Places.Rational.Proofs
