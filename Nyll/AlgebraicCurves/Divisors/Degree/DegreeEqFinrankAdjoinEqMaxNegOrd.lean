/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Degree.FinrankAdjoinLeDegreeEqMaxNegOrd
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeLeFinrankAdjoinEqMaxNegOrd
public import Nyll.AlgebraicCurves.Divisors.Degree.PoleDivisorTranscendental

/-! # Degree of the effective pole part -/

@[expose] public section

namespace AlgebraicCurve.Divisor

theorem degree_polePart {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] :
    degree (polePart K x) = (Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F : ℤ) := by
  have lo := finrank_adjoin_le_degree_of_eq_max_neg_ord x hx (polePart K x) (polePart_apply x)
  have hi := degree_le_finrank_adjoin_of_eq_max_neg_ord x hx (polePart K x) (polePart_apply x)
  exact le_antisymm hi lo

theorem degree_eq_finrank_adjoin_of_eq_max_neg_ord
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x)) :
    Divisor.degree D = (Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F : ℤ) := by
  have repr : D = polePart K x := Finsupp.ext fun v => (hD v).trans (polePart_apply x v).symm
  exact (congrArg degree repr).trans (degree_polePart x hx)

end AlgebraicCurve.Divisor
