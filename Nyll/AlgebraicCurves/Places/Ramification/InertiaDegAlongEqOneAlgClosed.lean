/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver

/-! # The multiplicity of a point pushed down over an algebraically closed field -/

@[expose] public section

namespace AlgebraicCurve.Place

theorem inertiaDegAlong_eq_one_of_isAlgClosed
    {K F F' : Type*} [Field K] [IsAlgClosed K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [IsCurveOver K F] [Algebra.EssFiniteType K F] [IsCurveOver K F'] [Algebra.EssFiniteType K F']
    (ψ : F →ₐ[K] F') (hψ : ψ.toRingHom.IsIntegral) (W : Place K F') :
    W.inertiaDegAlong ψ hψ = 1 := by
  have preserved := Divisor.degree_pushforwardAlong ψ hψ (Finsupp.single W (1 : ℤ))
  rw [Divisor.pushforwardAlong_single, Divisor.degree_single, Divisor.degree_single,
    IsCurveOver.deg_eq_one_of_isAlgClosed (W.restrictAlong ψ hψ),
    IsCurveOver.deg_eq_one_of_isAlgClosed W] at preserved
  simp only [Nat.cast_one, one_mul, mul_one] at preserved
  exact_mod_cast preserved

end AlgebraicCurve.Place
