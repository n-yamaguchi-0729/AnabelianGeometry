/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/-
NYLL credit covers local additions and compilation.
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Divisors.Norm.PushforwardNormFormulaSeparable

/-!
# Divisor pushforward div of is Separable
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs.Divisor_pushforward_div_of_isSeparable

open AlgebraicCurve AlgebraicCurve.Divisor

theorem _root_.AlgebraicCurve.Divisor.pushforward_div_of_isSeparable {K F F' : Type*} [Field K]
  [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [HasPrincipalDivisors K F'] {f : F'} (hf : f
  ≠ 0) {D : Divisor K F'} (hD : ∀ w, D w = w.ord f) {E : Divisor K F} (hE : ∀ v, E v = v.ord
  (Algebra.norm F f)) : Divisor.pushforward F D = E := by
  apply Finsupp.ext
  intro v
  rw [hE v]
  exact Divisor.pushforwardNormFormula_of_finiteSeparable f hf D hD v
end AlgebraicCurves.Divisors.Proofs.Divisor_pushforward_div_of_isSeparable
end ProofImplementation
