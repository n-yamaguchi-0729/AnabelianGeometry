/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.ValuationRings.OrdEqNegLogValuationSubringEq
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

import StacksFrontier.NumberTheory.Adeles.GlobalFunctionField.DedekindPlaces

/-!
# Orders and residue evaluation at finite places of a rational function field
-/

@[expose] public section

namespace AlgebraicCurve.RationalFunctionField

open IsDedekindDomain Polynomial WithZero

private theorem adicValuation_ofHeightOneSpectrum_eq {K : Type*} [Field K]
    (w : HeightOneSpectrum K[X]) (hsurj : Function.Surjective (w.valuation (RatFunc K))) :
    (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).adicValuation =
      w.valuation (RatFunc K) := by
  let v := Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w
  exact Valuation.eq_of_valuationSubring_eq_of_surjective v.adicValuation_valuationSubring
    (v.heightOneSpectrum.valuation_surjective _) hsurj

/-- The order is the negative logarithm of the polynomial prime valuation. -/
theorem ord_ofHeightOneSpectrum_eq_neg_log {K : Type*} [Field K]
    (w : HeightOneSpectrum (Polynomial K)) {p : Polynomial K} (hp : p ≠ 0)
    (hw : w.asIdeal = Ideal.span {p}) {f : RatFunc K} (hf : f ≠ 0) :
    (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).ord f =
      -WithZero.log (w.valuation (RatFunc K) f) := by
  let v := Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w
  let π := algebraMap K[X] (RatFunc K) p
  have hπ : w.valuation (RatFunc K) π = exp (-1 : ℤ) :=
    (w.valuation_of_algebraMap p).trans (w.intValuation_singleton hp hw)
  have hsurj : Function.Surjective (w.valuation (RatFunc K)) := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, map_zero _⟩
    · refine ⟨π ^ (-log a), ?_⟩
      rw [map_zpow₀, hπ, ← exp_zsmul, zsmul_eq_mul, mul_neg_one]
      change exp (- -log a) = a
      rw [neg_neg, exp_log ha]
  change v.ord f = _
  rw [← adicValuation_ofHeightOneSpectrum_eq w hsurj, v.adicValuation_eq_exp_neg_ord hf,
    log_exp, neg_neg]

/-- A polynomial has order given by the multiplicity of a generator of the prime. -/
theorem ord_ofHeightOneSpectrum_algebraMap_eq_multiplicity {K : Type*} [Field K]
    (w : HeightOneSpectrum K[X]) {p q : K[X]} (hw : w.asIdeal = Ideal.span {p})
    (hq : q ≠ 0) :
    (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).ord
      (algebraMap K[X] (RatFunc K) q) = (multiplicity p q : ℤ) := by
  rw [Place.ord, adicValuation_ofHeightOneSpectrum_eq w (w.valuation_surjective _),
    HeightOneSpectrum.valuation_of_algebraMap,
    w.intValuation_eq_exp_neg_multiplicity hq, hw, Ideal.multiplicity_span_eq_multiplicity,
    log_exp, neg_neg]

/-- A generator of the prime has order one. -/
theorem ord_ofHeightOneSpectrum_of_span {K : Type*} [Field K]
    (w : HeightOneSpectrum (Polynomial K)) {p : Polynomial K} (hp : p ≠ 0)
    (hw : w.asIdeal = Ideal.span {p}) :
    (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).ord
      (algebraMap (Polynomial K) (RatFunc K) p) = 1 := by
  have hp' : Irreducible p := by
    have h := w.isPrime
    rw [hw] at h
    exact ((Ideal.span_singleton_prime hp).mp h).irreducible
  rw [ord_ofHeightOneSpectrum_algebraMap_eq_multiplicity w hw hp,
    hp'.multiplicity_self, Nat.cast_one]

/-- A polynomial has the same order at the rational point as the multiplicity of its root. -/
theorem ord_placeOfPoint_algebraMap {K : Type*} [Field K] (a : K) {q : Polynomial K}
    (hq : q ≠ 0) : (placeOfPoint K a).ord (algebraMap (Polynomial K) (RatFunc K) q) =
      Polynomial.rootMultiplicity a q := by
  classical
  rw [placeOfPoint_eq_ofHeightOneSpectrum,
    ord_ofHeightOneSpectrum_algebraMap_eq_multiplicity _
      (heightOneSpectrumOfIrreducible_asIdeal K (irreducible_X_sub_C a)) hq,
    Polynomial.rootMultiplicity_eq_multiplicity q a, ite_eq_right hq]

/-- Evaluating a polynomial at its rational-function place is ordinary polynomial evaluation. -/
theorem evalAt_placeOfPoint_algebraMap {K : Type*} [Field K] (a : K) (q : Polynomial K) :
    (placeOfPoint K a).evalAt (algebraMap (Polynomial K) (RatFunc K) q) = q.eval a := by
  let w := heightOneSpectrumOfIrreducible K (irreducible_X_sub_C a)
  let v := Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w
  let ρ := residueOfHeightOneSpectrum K w
  have hsub : q - C (q.eval a) ∈ RingHom.ker ρ := by
    rw [ker_residueOfHeightOneSpectrum K w,
      heightOneSpectrumOfIrreducible_asIdeal K (irreducible_X_sub_C a), Ideal.mem_span_singleton]
    exact X_sub_C_dvd_sub_C_eval
  have hres : ρ q = ρ (C (q.eval a)) :=
    sub_eq_zero.mp ((map_sub ρ _ _).symm.trans (RingHom.mem_ker.mp hsub))
  rw [show placeOfPoint K a = v from rfl,
    v.evalAt_of_mem (algebraMap_mem_ofHeightOneSpectrum K w q)]
  change v.residueInv (ρ q) = q.eval a
  rw [hres, show ρ (C (q.eval a)) = IsLocalRing.residue v.toValuationSubring
      ⟨_, algebraMap_mem_ofHeightOneSpectrum K w (C (q.eval a))⟩ from rfl,
    ← v.evalAt_of_mem (algebraMap_mem_ofHeightOneSpectrum K w (C (q.eval a))),
    RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, v.evalAt_algebraMap]

end AlgebraicCurve.RationalFunctionField
