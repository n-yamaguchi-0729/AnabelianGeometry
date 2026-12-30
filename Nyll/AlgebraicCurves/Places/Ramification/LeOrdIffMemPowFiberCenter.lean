/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import StacksFrontier.NumberTheory.Adeles.GlobalFunctionField.DedekindPlaces

/-! # Orders and prime powers at a place's center -/

@[expose] public section

open IsDedekindDomain WithZero UniqueFactorizationMonoid

namespace AlgebraicCurve.Place

/-- The height-one valuation of the center gives the same normalized order as the place. -/
theorem neg_log_valuation_fiberCenter_eq_ord {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] {v : Place K F} {w : Place K F'}
    (hw : w.restrict F = v) {x : F'} (hx : x ≠ 0) :
    -log ((fiberCenter F' v hw).valuation F' x) = w.ord x := by
  let P := fiberCenter F' v hw
  have hV : (P.valuation F').valuationSubring = w.adicValuation.valuationSubring := by
    rw [w.adicValuation_valuationSubring, toValuationSubring_eq_of_restrict_eq hw,
      HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  have hvaluation : P.valuation F' = w.adicValuation :=
    Valuation.eq_of_valuationSubring_eq_of_surjective hV
      (P.valuation_surjective F') (w.heightOneSpectrum.valuation_surjective F')
  change -log (P.valuation F' x) = _
  rw [hvaluation, w.adicValuation_eq_exp_neg_ord hx, log_exp, neg_neg]

private theorem ord_algebraMap_eq_multiplicity_fiberCenter {K F F' : Type*}
    [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    {v : Place K F} {w : Place K F'} (hw : w.restrict F = v)
    {c : integralClosureAt F' v} (hc : c ≠ 0) :
    w.ord (algebraMap (integralClosureAt F' v) F' c) =
      (multiplicity (fiberCenter F' v hw).asIdeal (Ideal.span {c}) : ℤ) := by
  let P := fiberCenter F' v hw
  have hcF : algebraMap (integralClosureAt F' v) F' c ≠ 0 :=
    (IsFractionRing.injective (integralClosureAt F' v) F').ne_iff.mpr hc
  rw [← neg_log_valuation_fiberCenter_eq_ord hw hcF, HeightOneSpectrum.valuation_of_algebraMap,
    P.intValuation_eq_exp_neg_multiplicity hc, log_exp, neg_neg]

/-- The order of an integral element bounds exactly the powers of the center containing it. -/
theorem le_ord_iff_mem_pow_fiberCenter {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] {v : Place K F} {w : Place K F'}
    (hw : w.restrict F = v) {c : integralClosureAt F' v} (hc : c ≠ 0) (n : ℕ) :
    (n : ℤ) ≤ w.ord (algebraMap (integralClosureAt F' v) F' c) ↔
      c ∈ (fiberCenter F' v hw).asIdeal ^ n := by
  let P := fiberCenter F' v hw
  have hP := P.intValuation_le_pow_iff_mem c n
  rw [P.intValuation_eq_exp_neg_multiplicity hc, exp_le_exp, neg_le_neg_iff] at hP
  rw [ord_algebraMap_eq_multiplicity_fiberCenter hw hc]
  exact hP

/-- The center occurs in the factorization of a principal ideal with multiplicity given by
the order at the extending place. -/
theorem count_normalizedFactors_span_singleton {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] {v : Place K F} {w : Place K F'}
    (hw : w.restrict F = v) {c : integralClosureAt F' v} (hc : c ≠ 0) :
    (normalizedFactors (Ideal.span {c})).count (fiberCenter F' v hw).asIdeal =
      (w.ord (algebraMap (integralClosureAt F' v) F' c)).toNat := by
  have h := ord_algebraMap_eq_multiplicity_fiberCenter hw hc
  rw [multiplicity_eq_count_normalizedFactors (fiberCenter F' v hw).irreducible, normalize_eq] at h
  exact (congrArg Int.toNat h).symm

end AlgebraicCurve.Place
