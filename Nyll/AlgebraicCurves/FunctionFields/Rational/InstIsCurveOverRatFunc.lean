/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncHasPrincipalDivisors
public import Nyll.AlgebraicCurves.Places.ValuationRings.OrdEqNegLogValuationSubringEq
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.DedekindDomain.Factorization

import Nyll.AlgebraicCurves.Divisors.Principal.HasPrincipalDivisorsFiniteDimensional
import Nyll.AlgebraicCurves.Places.Residue.FiniteResidueFieldFiniteDimensional

/-! # Finite separable covers of the rational function field

The differential generator and the norm formula use the same tower. Residue
finiteness follows from Stacks Tag 0ASH for the restricted valuation rings.
-/

public section

namespace AlgebraicCurve

/-- A finite separable cover of the rational function field is a curve over its constants. -/
theorem isCurveOver_of_finite_separable_ratFunc (K F : Type*) [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] [Algebra.IsSeparable (RatFunc K) F] :
    IsCurveOver K F := by
  have : HasPrincipalDivisors K (RatFunc K) := RationalFunctionField.hasPrincipalDivisors K
  refine {
    toHasPrincipalDivisors :=
      hasPrincipalDivisors_of_finiteDimensional_of_isSeparable_of_hasPrincipalDivisors K
        (RatFunc K) F
    finiteResidue := ?_
    kaehler_free_rank_one := KaehlerDifferential.rank_of_generator K
      (KaehlerDifferential.towerGenerator K (F := F))
  }
  intro w
  let v := w.restrict (RatFunc K)
  have : Module.Finite K v.ResidueField :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero (RationalFunctionField.deg_ne_zero v))
  have : Module.Finite v.ResidueField w.ResidueField :=
    Place.finite_residueField_of_finiteDimensional (F := RatFunc K) w
  exact Module.Finite.trans v.ResidueField w.ResidueField

/-- Apply the cover criterion to the identity extension. -/
theorem instIsCurveOverRatFunc (K : Type*) [Field K] : IsCurveOver K (RatFunc K) :=
  isCurveOver_of_finite_separable_ratFunc K (RatFunc K)

end AlgebraicCurve
