/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonneg
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.IsAlgebraicAdjoinTranscendental
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
public import Mathlib.FieldTheory.Perfect
public import Nyll.AlgebraicCurves.Places.Orders.SeparableAdjoinOrdEqOne
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CurveIffTranscendentalFiniteDimensional
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonnegPerfectField

import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental

/-!
# Orders of differentials in a local parameter
-/

@[expose] public section

section

namespace AlgebraicCurve.Place

open KaehlerDifferential

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
private theorem order_of_chosen_expansion [PerfectField K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) (a : F) :
    v.ordDiff (a • D K F v.orderUniformizer) = v.ord a := by
  have one := v.ord_uniformizer
  exact congrArg v.ord (diffCoeff_smul_D_eq_of_ord_eq_one x v one a)

-- Changing a local parameter multiplies the coefficient by an element of order zero.
private theorem order_of_local_expansion [PerfectField K] [Algebra.EssFiniteType K F]
    [IsCurveOver K F] (v : Place K F) {t : F} (ht : v.ord t = 1) (a : F) :
    v.ordDiff (a • D K F t) = v.ord a := by
  obtain ⟨x, _, finite, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  have hu := v.ord_uniformizer
  obtain ⟨u, unit, changeCoord⟩ :=
    exists_ord_eq_zero_D_eq_smul_D_of_isCurveOver v v.orderUniformizer t hu ht
  have nz : u ≠ 0 := by
    intro h
    exact D_ne_zero_of_ord_eq_one x v ht (by rw [changeCoord, h, zero_smul])
  rw [changeCoord, smul_smul, order_of_chosen_expansion x v]
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_mul]
  · rw [v.ord_mul ha nz, unit, add_zero]

variable [CharZero K] (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]

include x in
theorem ordDiff_eq_ord_diffCoeff (v : Place K F) {t : F} (ht : v.ord t = 1) (ω : Ω[F⁄K]) :
    v.ordDiff ω = v.ord (Place.diffCoeff t ω) := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  have tr := v.transcendental_of_ord_ne_zero (t := t) (by rw [ht]; exact one_ne_zero)
  have finite := finiteDimensional_adjoin_of_transcendental x tr
  have : Algebra.EssFiniteType K F :=
    essFiniteType_of_finiteDimensional_adjoin_simple finite
  have : IsCurveOver K F := isCurveOver_of_transcendental_of_perfectField tr finite
  exact (congrArg v.ordDiff (diffCoeff_smul_D_of_ord_eq_one x v ht ω)).symm.trans
    (order_of_local_expansion v ht _)

end AlgebraicCurve.Place

end

noncomputable section

open AlgebraicCurve AlgebraicCurve.Place KaehlerDifferential

theorem _root_.AlgebraicCurve.Place.ordDiff_smul_of_perfectField {K F : Type*} [Field K] [Field F]
  [Algebra K F] [PerfectField K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F] (v : AlgebraicCurve.Place K
      F) {g : F} (hg : g ≠ 0) {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    v.ordDiff (g • ω) = v.ord g + v.ordDiff ω := by
  have one := v.ord_uniformizer
  let a := diffCoeff v.orderUniformizer ω
  have expand : a • D K F v.orderUniformizer = ω :=
    diffCoeff_smul_D_of_ord_eq_one x v one ω
  have nz : a ≠ 0 := fun hz => hω (expand.symm.trans (by rw [hz, zero_smul]))
  calc
    v.ordDiff (g • ω) = v.ordDiff ((g * a) • D K F v.orderUniformizer) := by rw [mul_smul, expand]
    _ = v.ord g + v.ord a := (order_of_chosen_expansion x v _).trans (v.ord_mul hg nz)
    _ = v.ord g + v.ordDiff ω := rfl

theorem _root_.AlgebraicCurve.Place.ordDiff_smul {K F : Type*} [Field K] [Field F] [Algebra K F]
  [CharZero K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F] (v : AlgebraicCurve.Place K
      F) {g : F} (hg : g ≠ 0) {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    v.ordDiff (g • ω) = v.ord g + v.ordDiff ω := by
  exact v.ordDiff_smul_of_perfectField x hg hω

theorem _root_.AlgebraicCurve.Place.ordDiff_zero_of_perfectField {K F : Type*} [Field K] [Field F]
  [Algebra K F] [PerfectField K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : AlgebraicCurve.Place K F) :
    v.ordDiff 0 = 0 := by
  simpa only [zero_smul, v.ord_zero] using order_of_chosen_expansion x v 0

theorem _root_.AlgebraicCurve.Place.ordDiff_zero {K F : Type*} [Field K] [Field F] [Algebra K F]
  [CharZero K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F] (v : AlgebraicCurve.Place K
      F) :
    v.ordDiff 0 = 0 := by
  exact v.ordDiff_zero_of_perfectField x

theorem _root_.AlgebraicCurve.Place.ordDiff_eq_ordDifferential_of_perfectField {K F : Type*} [Field
  K]
    [Field F] [Algebra K F] [PerfectField K] [Algebra.EssFiniteType K F]
    [AlgebraicCurve.IsCurveOver K F] (v : AlgebraicCurve.Place K F) (ω : Ω[F⁄K]) :
    v.ordDiff ω = v.ordDifferential ω := by
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver v
  exact (congrArg v.ordDiff (v.differentialCoeff_smul_dCoord ω)).symm.trans
    (order_of_local_expansion v v.ord_uniformizer (v.differentialCoeff ω))

theorem _root_.AlgebraicCurve.Place.ordDiff_eq_ordDifferential {K F : Type*} [Field K] [Field F]
  [Algebra K F]
    [CharZero K] [Algebra.EssFiniteType K F] [AlgebraicCurve.IsCurveOver K F]
    (v : AlgebraicCurve.Place K F) (ω : Ω[F⁄K]) :
    v.ordDiff ω = v.ordDifferential ω := by
  exact v.ordDiff_eq_ordDifferential_of_perfectField ω

end
