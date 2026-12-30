/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Divisors.Principal.HasPrincipalDivisorsTranscendentalSeparable
public import Nyll.AlgebraicCurves.Places.Residue.FiniteResidueFieldFiniteDimensional
public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparableRationalCoordinate

/-! # A separating coordinate presents a finite separable rational cover -/

public section

namespace AlgebraicCurve

theorem isCurveOver_of_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    {x : F} (htr : Transcendental K x)
    (hfd : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F) :
    IsCurveOver K F := by
  obtain ⟨a, tower, finite, separable, -⟩ :=
    FunctionField.exists_finite_separable_ratFunc_algebra_with_X_eq htr hfd hsep
  exact isCurveOver_of_finite_separable_ratFunc K F

end AlgebraicCurve
