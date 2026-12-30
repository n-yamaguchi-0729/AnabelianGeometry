/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.Construction.Construction
public import Nyll.AlgebraicCurves.Models.FunctionFields.FieldReparametrization
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Models.Charts.ProperSmoothPlacesAffineCoverGlued

public import Mathlib.Algebra.Field.Shrink
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparableRationalCoordinate

/-! # A curve model over a perfect field -/

@[expose] public section

open IntermediateField AlgebraicCurve

universe u v

theorem AlgebraicCurve.CurveModel.nonempty_of_perfectField
    (K : Type u) (L : Type v) [Field K] [PerfectField K] [Field L] [Algebra K L]
    (hfg : ∃ x : L, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      L)) L) :
    Nonempty (CurveModel K L) := by
  obtain ⟨x, hx, fin⟩ := hfg
  have : Algebra.EssFiniteType K L := essFiniteType_of_finiteDimensional_adjoin_simple fin
  have : Algebra.IsAlgebraic K⟮x⟯ L := Algebra.IsAlgebraic.of_finite _ _
  have degree := trdeg_eq_one_of_transcendental_of_isAlgebraic_adjoin hx
  have : Small.{u} L := by
    obtain ⟨_, _, _, _⟩ := FunctionField.exists_finite_ratFunc_algebra_with_X_eq hx fin
    exact small_of_injective (Module.finBasis (RatFunc K) L).equivFun.injective
  let e : Shrink.{u} L ≃ₐ[K] L := Shrink.algEquiv K L
  have : Algebra.EssFiniteType K (Shrink.{u} L) :=
    Algebra.EssFiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  have reduced : Algebra.trdeg K (Shrink.{u} L) = 1 := by
    have eq := le_antisymm (lift_trdeg_le_of_injective e.toAlgHom e.injective)
      (lift_trdeg_le_of_surjective e.toAlgHom e.surjective)
    simpa only [degree, Cardinal.lift_one, Cardinal.lift_eq_one] using eq
  obtain ⟨t, ht, finite, sep⟩ := exists_separating_transcendental_of_trdeg_eq_one reduced
  have : Fact (t ≠ 0) := ⟨fun eq => ht (eq ▸ isAlgebraic_zero)⟩
  exact ⟨(CurveModel.ofSeparatingParameter K t ht).reparametrizeField e⟩
