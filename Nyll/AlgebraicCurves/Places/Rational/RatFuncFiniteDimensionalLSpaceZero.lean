/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index

/-! # Finite dimension of the degree-zero Riemann space -/

@[expose] public section

namespace AlgebraicCurve.RationalFunctionField

theorem finiteDimensional_lSpace_zero_of_constantsAreBase
    (K : Type*) [Field K] (F : Type*) [Field F] [Algebra K F]
    (hC : ConstantsAreBase K F) :
    FiniteDimensional K (LSpace (0 : Divisor K F)) := by
  apply FiniteDimensional.of_finrank_pos
  change 0 < ell (0 : Divisor K F)
  rw [ell_zero_eq_one_of_constantsAreBase hC]
  exact Nat.zero_lt_one

end AlgebraicCurve.RationalFunctionField
