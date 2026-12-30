/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Principal.HasPrincipalDivisorsFiniteDimensional
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncHasPrincipalDivisors
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparableRationalCoordinate

/-!
Principal divisors for separable function fields with a transcendental coordinate.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs.HasPrincipalDivisors_of_transcendental_of_isSeparable
open AlgebraicCurve IntermediateField

noncomputable section

theorem _root_.AlgebraicCurve.hasPrincipalDivisors_of_transcendental_of_isSeparable {K F :
    Type*} [Field K] [Field F] [Algebra K F]
    {x : F} (htr : Transcendental K x)
    (hfd : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F) :
    HasPrincipalDivisors K F := by
  obtain ⟨a, hTower, hFinite, hSeparable, -⟩ :=
    AlgebraicCurve.FunctionField.exists_finite_separable_ratFunc_algebra_with_X_eq htr hfd hsep
  exact @hasPrincipalDivisors_of_finiteDimensional_of_isSeparable_of_hasPrincipalDivisors
    K (RatFunc K) F _ _ _ _ _ a hTower hFinite hSeparable
    (RationalFunctionField.hasPrincipalDivisors K)
end
end AlgebraicCurves.Divisors.Proofs.HasPrincipalDivisors_of_transcendental_of_isSeparable
end ProofImplementation
