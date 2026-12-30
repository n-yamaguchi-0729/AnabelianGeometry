/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeEqFinrankAdjoinEqMaxNegOrd
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosedTranscendental

/-! # Pole degree over an algebraically closed constant field -/

@[expose] public section

namespace AlgebraicCurve

theorem degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x)) :
    Divisor.degree D = (Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F : ℤ) := by
  have : IsCurveOver K F := isCurveOver_of_transcendental_of_perfectField hx inferInstance
  have : Module.Finite K ↥(LSpace (0 : Divisor K F)) := by
    rw [show LSpace (0 : Divisor K F) = LinearMap.range (Algebra.linearMap K F) from
      constantsAreBase_of_isAlgClosed_of_transcendental x hx]
    exact Module.Finite.range (Algebra.linearMap K F)
  exact Divisor.degree_eq_finrank_adjoin_of_eq_max_neg_ord x hx D hD

end AlgebraicCurve
