/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
import Nyll.AlgebraicCurves.FunctionFields.InfiniteSetOfIsClosedSingleton

/-! # Infinitely many places of a curve model -/

@[expose] public section

open AlgebraicCurve AlgebraicGeometry

universe u v

theorem AlgebraicCurve.CurveModel.infinite_place {K : Type u} [Field K] [IsAlgClosed K]
  {F : Type v} [Field F] [Algebra K F]
    (M : CurveModel K F) : Infinite (Place K F) := by
  have closed : (closedPoints M.C).Infinite := by
    rw [show closedPoints M.C = {x : M.C | IsClosed ({x} : Set M.C)} from
      Set.ext fun _ => mem_closedPoints_iff]
    exact infinite_setOf_isClosed_singleton M.toBase
  have : Infinite (closedPoints M.C) := Set.infinite_coe_iff.mpr closed
  exact Infinite.of_injective M.placeEquiv M.placeEquiv.injective
