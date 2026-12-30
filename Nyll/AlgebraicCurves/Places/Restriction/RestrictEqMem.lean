/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Basic

/-! # Restricting places along algebraic extensions -/

@[expose] public section

/-- A place restricts to the given base place when its valuation ring contains the base
valuation ring. -/
theorem AlgebraicCurve.Place.restrict_eq_of_forall_mem {K F L : Type*} [Field K] [Field F]
  [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [Algebra.IsIntegral F L]
    (w : AlgebraicCurve.Place K F) (Q : AlgebraicCurve.Place K L)
    (hQ : ∀ y ∈ w.toValuationSubring, algebraMap F L y ∈ Q.toValuationSubring) :
    Q.restrict F = w := by
  have hle : w.toValuationSubring ≤ (Q.restrict F).toValuationSubring :=
    fun y hy => hQ y hy
  exact Place.ext (ValuationSubring.eq_of_le_of_ne_top _ hle (Q.restrict F).ne_top').symm
