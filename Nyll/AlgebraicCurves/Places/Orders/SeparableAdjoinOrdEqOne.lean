/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.IsAlgebraicAdjoinTranscendental
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.Relrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Unramified.Field
import Nyll.AlgebraicCurves.Places.Orders.SeparableAdjoinOrdNeZeroCastNatAbsNeZero

/-! # An element of order one is a separating coordinate -/

@[expose] public section

namespace AlgebraicCurve.Place

open IntermediateField

theorem isSeparable_adjoin_of_ord_eq_one {K F : Type*} [Field K]
  [Field F] [Algebra K F] [PerfectField K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : AlgebraicCurve.Place K F) {t : F} (ht : v.ord t = 1) :
    Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F := by
  refine v.isSeparable_adjoin_of_ord_ne_zero_of_cast_natAbs_ne_zero x (ht.trans_ne one_ne_zero) ?_
  rw [ht, Int.natAbs_one, Nat.cast_one]
  exact one_ne_zero

end AlgebraicCurve.Place
