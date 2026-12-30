/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Ramification.FiberCenterResidueComparison
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.Perfect
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry

/-! # Integral coefficients of exact differentials

A local parameter generates the differential lattice. Its nonzero
differential identifies the integral scalar with the chosen coefficient.
-/

@[expose] public section

open AlgebraicCurve KaehlerDifferential

theorem AlgebraicCurve.Place.diffCoeff_D_mem_of_curve
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (v : Place K F) {t : F} (ht : v.ord t = 1) (basis : D K F t ≠ 0)
    {f : F} (mem : f ∈ v.toValuationSubring) :
    Place.diffCoeff t (D K F f) ∈ v.toValuationSubring := by
  obtain ⟨a, regular, eq⟩ := exists_mem_D_eq_smul_D_of_isCurveOver v ht mem
  have unique : Place.diffCoeff t (D K F f) = a :=
    smul_left_injective F basis ((Place.diffCoeff_smul_D ⟨a, eq⟩).trans eq)
  exact unique.symm ▸ regular

namespace AlgebraicCurves.Places.Proofs.Place_ord_diffCoeff_D_nonneg_of_isSeparable
namespace AlgebraicCurve.FF2R4p

theorem ord_diffCoeff_D_nonneg_of_isSeparable {K F : Type*} [Field K] [Field F] [Algebra K F]
    [PerfectField K] (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : AlgebraicCurve.Place K F) {t : F} (ht : v.ord t = 1)
    [Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F]
    {f : F} (hf : 0 ≤ v.ord f) :
    0 ≤ v.ord (AlgebraicCurve.Place.diffCoeff t (KaehlerDifferential.D K F f)) := by
  have tr : Transcendental K t := v.transcendental_of_ord_ne_zero (ht.trans_ne one_ne_zero)
  have finite := finiteDimensional_adjoin_of_transcendental x tr
  have : IsCurveOver K F := isCurveOver_of_transcendental tr finite inferInstance
  have : Algebra.EssFiniteType K F := essFiniteType_of_finiteDimensional_adjoin_simple finite
  exact v.ord_nonneg_of_mem (v.diffCoeff_D_mem_of_curve ht
    (D_ne_zero_of_transcendental K t tr) (v.integral_iff_order.mpr hf))

end AlgebraicCurve.FF2R4p

theorem _root_.AlgebraicCurve.Place.ord_diffCoeff_D_nonneg_of_isSeparable {K F : Type*} [Field K]
  [Field F] [Algebra K F] [PerfectField K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] (v : AlgebraicCurve.Place K
      F) {t : F}
    (ht : v.ord t = 1)
    [Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F] {f : F} (hf : 0 ≤ v.ord f) :
    0 ≤ v.ord (AlgebraicCurve.Place.diffCoeff t (KaehlerDifferential.D K F f)) := by
  exact AlgebraicCurve.FF2R4p.ord_diffCoeff_D_nonneg_of_isSeparable x v ht hf

end AlgebraicCurves.Places.Proofs.Place_ord_diffCoeff_D_nonneg_of_isSeparable
