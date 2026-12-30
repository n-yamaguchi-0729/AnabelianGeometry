/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.RingTheory.Localization.FractionRing
import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField

/-! # Dimension and transcendence degree of affine domains -/

universe u v

/-- Apply Stacks 00P0 and descend the transcendence degree across the fraction field. -/
public theorem Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType (k : Type u) [Field k]
  (A : Type v) [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    ringKrullDim A = (Cardinal.toENat (Algebra.trdeg k A) : WithBot ℕ∞) := by
  have : Algebra.IsAlgebraic A (FractionRing A) :=
    IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  have tower := trdeg_add_eq k A (A := FractionRing A)
  rw [trdeg_eq_zero (R := A) (A := FractionRing A), add_zero] at tower
  rw [tower]
  exact (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u, v, v, v}
    k A (FractionRing A)).1
