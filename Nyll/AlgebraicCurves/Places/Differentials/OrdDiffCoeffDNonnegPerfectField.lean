/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Places.Orders.SeparableAdjoinOrdEqOne
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonnegSeparable
import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField

/-! # Integral differential coefficients over a perfect field -/

@[expose] public section

namespace AlgebraicCurve.Place

theorem ord_diffCoeff_D_nonneg_of_perfectField {K F : Type*} [Field K]
  [Field F] [Algebra K F] [PerfectField K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] (v : AlgebraicCurve.Place K
      F) {t : F}
    (ht : v.ord t = 1) {f : F} (hf : 0 ≤ v.ord f) :
    0 ≤ v.ord (AlgebraicCurve.Place.diffCoeff t (KaehlerDifferential.D K F f)) := by
  have tr : Transcendental K t := v.transcendental_of_ord_ne_zero (ht.trans_ne one_ne_zero)
  have finite := finiteDimensional_adjoin_of_transcendental x tr
  have : IsCurveOver K F := isCurveOver_of_transcendental_of_perfectField tr finite
  have : Algebra.EssFiniteType K F := essFiniteType_of_finiteDimensional_adjoin_simple finite
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  apply v.integral_iff_order.mp
  exact v.diffCoeff_D_mem_of_curve ht (D_ne_zero_of_ord_eq_one x v ht) (v.integral_iff_order.mpr hf)

end AlgebraicCurve.Place
