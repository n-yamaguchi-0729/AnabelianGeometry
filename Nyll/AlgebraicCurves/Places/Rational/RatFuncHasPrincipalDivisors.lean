/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/-
NYLL credit covers local additions and compilation.
-/

module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncDegreeEqZeroEqOrdAlgebraMap
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.Data.Finsupp.Indicator

/-!
# RationalFunctionField hasPrincipalDivisors

A rational function field has principal divisors with finite support and degree zero.
-/

@[expose] public section

namespace AlgebraicCurve.RationalFunctionField

theorem hasPrincipalDivisors (K : Type*) [Field K] : HasPrincipalDivisors K (RatFunc K) := by
  constructor
  intro f hf
  let hsupport := finite_setOf_ord_ne_zero hf
  let coeff (v : Place K (RatFunc K)) (_ : v ∈ hsupport.toFinset) := v.ord f
  let D : Divisor K (RatFunc K) := Finsupp.indicator hsupport.toFinset coeff
  have hD (v : Place K (RatFunc K)) : D v = v.ord f := by
    classical
    by_cases hv : v ∈ hsupport.toFinset
    · exact Finsupp.indicator_of_mem hv coeff
    · rw [show D v = 0 from Finsupp.indicator_of_notMem hv coeff]
      exact (not_ne_iff.mp (fun h => hv (hsupport.mem_toFinset.mpr h))).symm
  exact ⟨D, hD, degree_eq_zero_of_forall_eq_ord D hD⟩

end AlgebraicCurve.RationalFunctionField
