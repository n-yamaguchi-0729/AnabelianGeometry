/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
import Mathlib.RingTheory.Smooth.Field
import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparableRationalCoordinate
import StacksFrontier.FieldTheory.KaehlerDifferential.CartierEquality
import StacksFrontier.RingTheory.FormallySmooth.FieldCotangent

/-! # The curve condition over a perfect field -/

@[expose] public section

namespace AlgebraicCurve

open KaehlerDifferential

/-- A field finite over a transcendental simple extension of a perfect field is a curve field. -/
theorem isCurveOver_of_transcendental_of_perfectField {K F : Type*} [Field K] [Field F]
    [Algebra K F] [PerfectField K] {x : F} (htr : Transcendental K x)
    (hfd : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F) : IsCurveOver K F := by
  have : Algebra.EssFiniteType K F := essFiniteType_of_finiteDimensional_adjoin_simple hfd
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  have htd := trdeg_eq_one_of_transcendental_of_isAlgebraic_adjoin htr
  have : Subsingleton (Algebra.H1Cotangent K F) :=
    (Algebra.formallySmooth_iff_subsingleton_h1Cotangent K F).mp inferInstance
  have hcartier := (trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent K F).2.2
  have htdNat : Cardinal.toNat (Algebra.trdeg K F) = 1 := Cardinal.toNat_eq_one.mpr htd
  have hzero : Module.finrank F (Algebra.H1Cotangent K F) = 0 := Module.finrank_zero_of_subsingleton
  rw [htdNat, Nat.cast_one, hzero, Nat.cast_zero, sub_zero] at hcartier
  have hdim : Module.finrank F Ω[F⁄K] = 1 := by exact_mod_cast hcartier.symm
  obtain ⟨t, ht, htfinite, htseparable⟩ := exists_separating_transcendental_of_trdeg_eq_one htd
  obtain ⟨_, _, _, _, _⟩ :=
    FunctionField.exists_finite_separable_ratFunc_algebra_with_X_eq ht htfinite htseparable
  have hRat := instIsCurveOverRatFunc K
  refine {
    toHasPrincipalDivisors :=
      hasPrincipalDivisors_of_transcendental_of_isSeparable ht htfinite htseparable
    finiteResidue := ?_
    kaehler_free_rank_one := ⟨inferInstance, hdim⟩
  }
  intro v
  have : Module.Finite K (v.restrict (RatFunc K)).ResidueField := hRat.finiteResidue _
  have : Module.Finite (v.restrict (RatFunc K)).ResidueField v.ResidueField :=
    Place.finite_residueField_of_finiteDimensional v
  exact Module.Finite.trans (v.restrict (RatFunc K)).ResidueField v.ResidueField

end AlgebraicCurve
