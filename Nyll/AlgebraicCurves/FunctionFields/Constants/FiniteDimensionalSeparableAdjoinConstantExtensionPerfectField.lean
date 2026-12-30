/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantSeparatingParameter
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental

/-!
# Separating parameters over perfect constants

Compute the transcendence degree on the source and transport a separating
parameter together with the primitive element argument.
-/

@[expose] public section

namespace AlgebraicCurve

open IntermediateField

theorem exists_finiteDimensional_isSeparable_adjoin_of_constantFieldExtension_of_perfectField
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [PerfectField K]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (_hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤) :
    ∃ t' : F', FiniteDimensional (IntermediateField.adjoin K' ({t'} : Set F')) F' ∧
      Algebra.IsSeparable (IntermediateField.adjoin K' ({t'} : Set F')) F' := by
  obtain ⟨x, transcendental, finite⟩ := hfg
  have : Algebra.EssFiniteType K F := essFiniteType_of_finiteDimensional_adjoin_simple finite
  have : Algebra.IsAlgebraic K⟮x⟯ F := Algebra.IsAlgebraic.of_finite _ _
  have dim := trdeg_eq_one_of_transcendental_of_isAlgebraic_adjoin transcendental
  obtain ⟨t, _, dimT, sepT⟩ := exists_separating_transcendental_of_trdeg_eq_one dim
  exact ⟨algebraMap F F' t,
    finite_separable_adjoin_constantBaseChange (K := K) (K' := K') t hgen⟩

end AlgebraicCurve
