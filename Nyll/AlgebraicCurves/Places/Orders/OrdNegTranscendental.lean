/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.ValuationRings.PlaceExtension
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# A transcendental coordinate has a pole above infinity
-/

@[expose] public section

namespace AlgebraicCurve.Place

open scoped IntermediateField in
/-- A transcendental coordinate of finite index has a pole at a place above infinity. -/
theorem exists_ord_neg_of_transcendental_of_finiteDimensional
    {K F : Type*} [Field K] [Field F] [Algebra K F] (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] :
    ∃ v : Place K F, v.ord x < 0 := by
  classical
  have : Algebra.IsAlgebraic K⟮x⟯ F := Algebra.IsAlgebraic.of_finite _ _
  let e := RatFunc.algEquivOfTranscendental x hx
  let v := RationalFunctionField.placeInfty K
  let W := v.toValuationSubring.comap e.symm.toRingHom
  have hX : (RatFunc.X : RatFunc K) ∉ v.toValuationSubring := by
    intro h
    have horder := v.ord_nonneg_of_mem h
    change 0 ≤ (RationalFunctionField.placeInfty K).ord RatFunc.X at horder
    rw [RationalFunctionField.ord_placeInfty_X] at horder
    exact (by decide : ¬ 0 ≤ (-1 : ℤ)) horder
  have heX : e RatFunc.X ∉ W := by
    intro h
    apply hX
    change e.symm (e RatFunc.X) ∈ v.toValuationSubring at h
    rwa [e.symm_apply_apply] at h
  have hW : W ≠ ⊤ := fun h => heX (h ▸ ValuationSubring.mem_top _)
  have hK (a : K) : algebraMap K K⟮x⟯ a ∈ W := by
    change e.symm (algebraMap K K⟮x⟯ a) ∈ v.toValuationSubring
    rw [e.symm.commutes]
    exact v.algebraMap_mem' a
  obtain ⟨w, hw⟩ :=
    _root_.AlgebraicCurve.Place.exists_comap_toValuationSubring_eq_of_ne_top_of_isAlgebraic x W hW
      hK
  refine ⟨w, lt_of_not_ge fun horder => ?_⟩
  apply heX
  rw [← hw]
  change (↑(e RatFunc.X) : F) ∈ w.toValuationSubring
  rw [show (↑(e RatFunc.X) : F) = x from RatFunc.algEquivOfTranscendental_X x hx]
  exact w.mem_toValuationSubring_of_ord_nonneg horder

/-- A separating coordinate of finite index has a pole at a place above infinity. -/
theorem exists_ord_neg_of_transcendental_of_isSeparable
    {K F : Type*} [Field K] [Field F] [Algebra K F] (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F] :
    ∃ v : Place K F, v.ord x < 0 :=
  exists_ord_neg_of_transcendental_of_finiteDimensional x hx

theorem exists_ord_neg_of_transcendental {K F : Type*} [Field K]
    [CharZero K] [Field F] [Algebra K F] (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] :
    ∃ v : Place K F, v.ord x < 0 :=
  exists_ord_neg_of_transcendental_of_finiteDimensional x hx

end AlgebraicCurve.Place
