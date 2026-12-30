/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Positive degree of a place

The residue field at a place is a nonzero finite-dimensional vector space over
the constant field.
-/

@[expose] public section

namespace AlgebraicCurve

theorem one_le_deg {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F] (P : Place K F) : 1 ≤ P.deg := by
  have : Module.Finite K P.ResidueField := IsCurveOver.finite_residueField P
  change 1 ≤ Module.finrank K P.ResidueField
  rw [← Module.finrank_self K]
  exact LinearMap.finrank_le_finrank_of_injective (f := Algebra.linearMap K P.ResidueField)
    (algebraMap K P.ResidueField).injective

end AlgebraicCurve
