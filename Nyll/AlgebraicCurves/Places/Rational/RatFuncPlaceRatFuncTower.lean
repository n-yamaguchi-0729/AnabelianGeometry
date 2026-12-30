/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparableRationalCoordinate
import Nyll.AlgebraicCurves.Places.ValuationRings.PlaceExtension

/-! # Poles of rational coordinates on finite separable covers -/

@[expose] public section

namespace AlgebraicCurve

namespace RationalFunctionField

/-- The image of the rational parameter has a pole on a finite separable cover. -/
theorem exists_pole_of_ratFunc_tower (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] [Algebra.IsSeparable (RatFunc K) F] :
    ∃ v : Place K F, algebraMap (RatFunc K) F RatFunc.X ∉ v.toValuationSubring := by
  classical
  obtain ⟨v, hv⟩ := Place.exists_comap_eq_toValuationSubring (F' := F) (placeInfty K)
  refine ⟨v, ?_⟩
  change (RatFunc.X : RatFunc K) ∉ v.toValuationSubring.comap (algebraMap (RatFunc K) F)
  rw [hv, placeInfty_toValuationSubring]
  exact X_not_mem_inftyValuationSubring K

theorem nonempty_place_of_ratFunc_tower (K : Type*)
  [Field K]
    (F : Type*) [Field F] [Algebra K F] [Algebra (RatFunc K) F]
    [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F] [Algebra.IsSeparable
      (RatFunc K) F] :
    Nonempty (AlgebraicCurve.Place K F) :=
  (exists_pole_of_ratFunc_tower K F).nonempty

end RationalFunctionField

/-- A finite separable extension of a simple transcendental field has a place. -/
theorem nonempty_place_of_transcendental_of_finiteDimensional
    (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F] (x : F) (hx : Transcendental k x)
    (hfin : FiniteDimensional ↥(IntermediateField.adjoin k ({x} : Set F)) F)
    [Algebra.IsSeparable ↥(IntermediateField.adjoin k ({x} : Set F)) F] :
    Nonempty (AlgebraicCurve.Place k F) := by
  obtain ⟨_, _, _, _, _⟩ :=
    FunctionField.exists_finite_separable_ratFunc_algebra_with_X_eq hx hfin inferInstance
  exact RationalFunctionField.nonempty_place_of_ratFunc_tower k F

end AlgebraicCurve
