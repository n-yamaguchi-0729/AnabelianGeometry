/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncStichtenothGenusExistsRatFuncTower
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncPlaceRatFuncTower
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncFiniteDimensionalLSpaceZero
import Nyll.AlgebraicCurves.Places.Rational.RatFuncIndexOfSpecialtyFinite
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.RiemannGenusBoundedIndexFinite

/-! The genus exists when the constant field is the base field. -/

@[expose] public section

open AlgebraicCurve

theorem AlgebraicCurve.RationalFunctionField.stichtenothGenusExists
    (K : Type*) [Field K] (F : Type*) [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] [Algebra.IsSeparable (RatFunc K) F]
    [IsCurveOver K F] (hC : ConstantsAreBase K F) :
    StichtenothGenusExists K F := by
  have : Nonempty (Place K F) := RationalFunctionField.nonempty_place_of_ratFunc_tower K F
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) :=
    RationalFunctionField.finiteDimensional_lSpace_zero_of_constantsAreBase K F hC
  have hfinite := RationalFunctionField.indexOfSpecialtyFinite_of_ratFunc_tower K F
  exact ⟨‹_›, ‹_›, exists_riemannGenusReachedAt_of_bounded
    (riemannGenusBounded_of_indexFinite hfinite)⟩
