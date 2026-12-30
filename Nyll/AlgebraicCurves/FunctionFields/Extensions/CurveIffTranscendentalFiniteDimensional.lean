/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental

/-! # Characterization of curve fields by transcendence degree -/

public section

namespace AlgebraicCurve

open IntermediateField

/-- For finitely generated fields over perfect constants, Cartier's equality and
a separating transcendence basis identify the curve condition with dimension one. -/
theorem isCurveOver_iff_trdeg_eq_one {K F : Type*} [Field K] [Field F] [Algebra K F]
    [PerfectField K] [Algebra.EssFiniteType K F] :
    IsCurveOver K F ↔ Algebra.trdeg K F = 1 := by
  refine ⟨fun curve => IsCurveOver.trdeg_eq_one K F, fun hd => ?_⟩
  obtain ⟨x, hx, finite, sep⟩ := exists_separating_transcendental_of_trdeg_eq_one hd
  exact isCurveOver_of_transcendental hx finite sep

theorem isCurveOver_iff_exists_transcendental_finiteDimensional {K : Type*}
  {F : Type*} [Field K] [Field F] [Algebra K F]
    [PerfectField K] [Algebra.EssFiniteType K F] :
    AlgebraicCurve.IsCurveOver K F ↔ ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F ∧
      Algebra.IsSeparable K⟮t⟯ F := by
  rw [isCurveOver_iff_trdeg_eq_one]
  refine ⟨exists_separating_transcendental_of_trdeg_eq_one, ?_⟩
  rintro ⟨t, ht, finite, -⟩
  have : Algebra.IsAlgebraic K⟮t⟯ F := Algebra.IsAlgebraic.of_finite _ _
  exact trdeg_eq_one_of_transcendental_of_isAlgebraic_adjoin ht

end AlgebraicCurve
