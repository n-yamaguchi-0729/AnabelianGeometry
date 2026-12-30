/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.EssentialFiniteness
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical

/-!
# Canonical divisors of the rational function field

The polynomial localization supplies essential finite type, so the general construction of
canonical divisors applies over every perfect base field.
-/

@[expose] public section

theorem AlgebraicCurve.instHasCanonicalDivisorRatFuncPerfectField (K : Type*) [Field K]
    [PerfectField K] [AlgebraicCurve.IsCurveOver K (RatFunc K)] :
    AlgebraicCurve.HasCanonicalDivisor (K := K) (F := RatFunc K) := by
  have : Algebra.EssFiniteType (Polynomial K) (RatFunc K) :=
    Algebra.EssFiniteType.of_isLocalization (RatFunc K) (nonZeroDivisors (Polynomial K))
  have : Algebra.EssFiniteType K (RatFunc K) :=
    Algebra.EssFiniteType.comp K (Polynomial K) (RatFunc K)
  exact AlgebraicCurve.hasCanonicalDivisor_of_isCurveOver (K := K) (F := RatFunc K)
