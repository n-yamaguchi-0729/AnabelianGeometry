/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField

/-! # Finite support of pole multiplicities -/

@[expose] public section

namespace AlgebraicCurve

/-- Effective pole part with the order convention at zero. -/
noncomputable def Divisor.polePart (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F]
    [HasPrincipalDivisors K F] (x : F) : Divisor K F :=
  Finsupp.ofSupportFinite (fun v : Place K F => max 0 (-v.ord x))
    ((HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := K) x).subset (by
      intro v hv hzero
      change max 0 (-v.ord x) ≠ 0 at hv
      exact hv (by rw [hzero, neg_zero, max_self])))

theorem Divisor.polePart_apply {K F : Type*} [Field K] [Field F] [Algebra K F]
    [HasPrincipalDivisors K F] (x : F) (v : Place K F) :
    Divisor.polePart K x v = max 0 (-v.ord x) := rfl

theorem exists_poleDivisor_of_transcendental
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] :
    ∃ D : Divisor K F, ∀ v : Place K F, D v = max 0 (-v.ord x) := by
  have : HasPrincipalDivisors K F :=
    (isCurveOver_of_transcendental_of_perfectField hx inferInstance).toHasPrincipalDivisors
  exact ⟨Divisor.polePart K x, Divisor.polePart_apply x⟩

end AlgebraicCurve
