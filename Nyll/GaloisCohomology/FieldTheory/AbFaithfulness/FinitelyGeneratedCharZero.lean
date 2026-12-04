/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.FinitelyGeneratedMixedCharacteristic
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.MixedCharacteristic
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Faithfulness.SigmaOrdinary

/-!
# Ab-faithfulness of finitely generated fields of characteristic zero

The mixed-characteristic valuation is constructed from finite generation.
-/

@[expose] public section

namespace AbFaithfulness

open ProCGroups.FiniteStepSolvableQuotients

universe u

/-- Finitely generated characteristic-zero fields are ab-faithful, by the
mixed-characteristic criterion applied to a discrete valuation on an affine integer model. -/
theorem finitelyGenerated_charZero_isAbFaithful
    (K : Type u) [Field K] [CharZero K] (hfg : Field.FG K) :
    IsAbFaithful Gal(AlgebraicClosure K/K) := by
  obtain ⟨p, hp, D, hD⟩ := FieldTheory.exists_mixedChar_DVF_of_fg K hfg
  have : Fact p.Prime := ⟨hp⟩
  have : CharP D.residueField p := hD
  exact IsSigmaAbFaithful.isAbFaithful
    (G := Gal(AlgebraicClosure K/K)) (sigma := {p})
    (abelianModPowerAction_faithful_and_isSigmaAbFaithful_of_mixedChar K D p).2

end AbFaithfulness
