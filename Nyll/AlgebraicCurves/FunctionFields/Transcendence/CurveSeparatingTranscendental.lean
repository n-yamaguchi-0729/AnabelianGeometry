/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTrdegEqOne
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
public import Nyll.AlgebraicCurves.Differentials.Local.Order

/-! # Separating coordinates of a curve function field -/

@[expose] public section

namespace AlgebraicCurve.IsCurveOver

open IntermediateField

/-- The function field of a curve over a perfect field has a separating coordinate. -/
theorem exists_separating_transcendental {K F : Type*} [Field K] [Field F] [Algebra K F]
    [PerfectField K] [Algebra.EssFiniteType K F] [AlgebraicCurve.IsCurveOver K F] :
    ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F ∧ Algebra.IsSeparable K⟮t⟯ F :=
  AlgebraicCurve.exists_separating_transcendental_of_trdeg_eq_one (trdeg_eq_one K F)

end AlgebraicCurve.IsCurveOver
