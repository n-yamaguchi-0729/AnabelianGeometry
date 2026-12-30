/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparatingRationalPresentation
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncStichtenothGenusExists

/-!
Existence of the Stichtenoth genus for a curve function field with base-field constants.
-/

@[expose] public section

open AlgebraicCurve

theorem AlgebraicCurve.stichtenothGenusExists_of_isCurveOver {K F : Type*}
    [Field K] [Field F] [Algebra K F] [PerfectField K]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] (hC : ConstantsAreBase K F) :
    StichtenothGenusExists K F := by
  obtain ⟨_, _, _, _⟩ := IsCurveOver.exists_separating_ratFunc_algebra (K := K) (F := F)
  exact RationalFunctionField.stichtenothGenusExists K F hC

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs
namespace StichtenothGenusExists_of_isCurveOver.AlgebraicCurve.TowerFreePort

theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] (hC : ConstantsAreBase K F) :
    StichtenothGenusExists K F :=
  _root_.AlgebraicCurve.stichtenothGenusExists_of_isCurveOver hC

end StichtenothGenusExists_of_isCurveOver.AlgebraicCurve.TowerFreePort
end AlgebraicCurves.Cohomology.RiemannRoch.Proofs
