/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.NormTrace.OrdNormEqSumFiberOverSeparable
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR

/-! # The divisor pushforward formula for a finite separable extension -/

@[expose] public section

open scoped BigOperators

namespace AlgebraicCurve.Divisor

/-- Divisor pushforward sends a principal divisor to the divisor of the field norm. -/
theorem pushforwardNormFormula_of_finiteSeparable
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] :
    Divisor.PushforwardNormFormula K F F' := by
  intro f hf D hD v
  classical
  let weight (w : Place K F') := (w.inertiaDeg F : ℤ) * D w
  have hfilter : D.support.filter (fun w => w.restrict F = v) ⊆ v.fiberOver F' :=
    fun _ hw => (Place.mem_fiberOver v).mpr (Finset.mem_filter.mp hw).2
  rw [Divisor.pushforward_apply, Place.ord_norm_eq_sum_fiberOver_of_isSeparable v hf]
  calc
    _ = ∑ w ∈ D.support.filter (fun w => w.restrict F = v), weight w := by
      rw [Finset.sum_filter]
      simp only [weight, mul_comm]
    _ = ∑ w ∈ v.fiberOver F', weight w := by
      refine Finset.sum_subset hfilter fun w hwfiber hwfilter => ?_
      have hw : w ∉ D.support :=
        fun h => hwfilter (Finset.mem_filter.mpr ⟨h, (Place.mem_fiberOver v).mp hwfiber⟩)
      simp only [weight, Finsupp.notMem_support_iff.mp hw, mul_zero]
    _ = ∑ w ∈ v.fiberOver F', (w.inertiaDeg F : ℤ) * w.ord f :=
      Finset.sum_congr rfl fun w _ => congrArg ((w.inertiaDeg F : ℤ) * ·) (hD w)

end AlgebraicCurve.Divisor
