/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CurveFiniteDimensionalAdjoinSimple
import Mathlib.RingTheory.Smooth.Field
import StacksFrontier.FieldTheory.KaehlerDifferential.CartierEquality
import StacksFrontier.RingTheory.FormallySmooth.FieldCotangent

/-! # Transcendence degree of a curve function field -/

@[expose] public section

namespace AlgebraicCurve.IsCurveOver

/-- The rank-one differential condition over a perfect field gives transcendence degree one
by Cartier's equality in Stacks Tag 07E1 and the vanishing in Tag 031Z. -/
theorem trdeg_eq_one (K F : Type*) [Field K] [Field F] [Algebra K F] [PerfectField K]
    [Algebra.EssFiniteType K F] [AlgebraicCurve.IsCurveOver K F] : Algebra.trdeg K F = 1 := by
  have : Subsingleton (Algebra.H1Cotangent K F) :=
    (Algebra.formallySmooth_iff_subsingleton_h1Cotangent K F).mp inferInstance
  have h := (trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent K F).2.2
  rw [AlgebraicCurve.IsCurveOver.finrank_kaehler, Module.finrank_zero_of_subsingleton,
    Nat.cast_zero, sub_zero] at h
  have hNat : Cardinal.toNat (Algebra.trdeg K F) = 1 := by exact_mod_cast h
  exact Cardinal.toNat_eq_one.mp hNat

end AlgebraicCurve.IsCurveOver
