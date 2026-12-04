/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Residue.ConstantResidueDegree
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Rational places in the same finite constant extension

The actual residue-degree formula is applied to the specified place. If its
original residue degree divides the constant extension degree, its residue
degree over the new constants is one. The valuation ring and its restriction
to the original function field are retained throughout.
-/

@[expose] public section

namespace AlgebraicCurve.Place

variable {k C K L : Type*} [Field k] [Finite k] [Field C] [Field K] [Field L]
  [Algebra k C] [Algebra k K] [Algebra k L] [Algebra C L] [Algebra K L]
  [IsScalarTower k C L] [IsScalarTower k K L]
  [FiniteDimensional k C] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [IsCurveOver k K]

/-- A place in the actual constant compositum is rational over its new
constants when the degree of its original restriction divides the actual
constant degree. No new place or residue-field identification is chosen. -/
theorem isRational_of_constantExtension_degree_dvd
    (hgen : Algebra.adjoin K (Set.range (algebraMap C L)) = ⊤)
    (W : Place C L)
    (hdegree : ((W.forgetConstants (K := k)).restrict K).deg ∣ Module.finrank k C) :
    W.IsRational := by
  apply (W.isRational_iff_deg_eq_one).mpr
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := k) (M := C))
  calc
    Module.finrank k C * W.deg = (W.forgetConstants (K := k)).deg :=
      (W.deg_forgetConstants (K := k)).symm
    _ = Nat.lcm (Module.finrank k C) ((W.forgetConstants (K := k)).restrict K).deg :=
      deg_forgetConstants_eq_lcm hgen W
    _ = Module.finrank k C := Nat.lcm_eq_left hdegree
    _ = Module.finrank k C * 1 := (Nat.mul_one _).symm

end AlgebraicCurve.Place
