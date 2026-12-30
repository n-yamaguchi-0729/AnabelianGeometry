/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonnegPerfectField
public import Nyll.AlgebraicCurves.Places.Basic
import Nyll.AlgebraicCurves.Places.Differentials.MulDiffCoeffDDivMemEvalAtEqIntCastOrd

/-! # A lower bound for the order of an exact differential

The logarithmic derivative multiplied by a uniformizer is integral, including
when the function has a pole. Its order measures the excess over the bound.
-/

public section

namespace AlgebraicCurve.Place

open KaehlerDifferential

theorem ord_parameter_mul_div {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) {t a f : F} (ht : v.ord t = 1) (ha : a ≠ 0) (hf : f ≠ 0) :
    v.ord (t * a / f) = 1 + v.ord a - v.ord f := by
  have nz : t ≠ 0 := by
    rintro rfl
    exact zero_ne_one (v.ord_zero.symm.trans ht)
  rw [div_eq_mul_inv, v.ord_mul (mul_ne_zero nz ha) (inv_ne_zero hf),
    v.ord_mul nz ha, ht, v.ord_inv, sub_eq_add_neg]

theorem ord_sub_one_le_ordDiff_D_of_perfectField {K F : Type*} [Field
  K] [Field F] [Algebra K F] [PerfectField K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] (v : AlgebraicCurve.Place K
      F) {f : F}
    (hD : KaehlerDifferential.D K F f ≠ 0) :
    v.ord f - 1 ≤ v.ordDiff (KaehlerDifferential.D K F f) := by
  have hf : f ≠ 0 := fun h => hD (by rw [h, map_zero])
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  have ht := v.ord_uniformizer
  let a := diffCoeff v.orderUniformizer (D K F f)
  have ha : a ≠ 0 := by
    intro zero
    apply hD
    rw [← diffCoeff_smul_D_of_ord_eq_one x v ht (D K F f)]
    exact (congrArg (fun b : F => b • D K F v.orderUniformizer) zero).trans (zero_smul _ _)
  have mem := (mul_diffCoeff_D_div_mem_and_evalAt_eq_intCast_ord x v ht hf).1
  have bound := v.ord_nonneg_of_mem mem
  erw [v.ord_parameter_mul_div ht ha hf] at bound
  change v.ord f - 1 ≤ v.ord a
  omega

end AlgebraicCurve.Place
