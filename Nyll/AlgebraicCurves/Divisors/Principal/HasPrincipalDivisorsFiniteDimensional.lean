/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Divisors.Norm.PushforwardNormFormulaSeparable
public import Nyll.AlgebraicCurves.Places.Orders.FiniteSetOfOrdNeZeroFiniteDimensional

/-!
# Principal divisors in finite separable extensions

The coefficients of the minimal polynomial bound the support of the divisor upstairs.
Its pushforward is the divisor of the field norm and determines its degree.
-/

@[expose] public section

namespace AlgebraicCurve

/-- The principal divisor property is preserved by finite separable field extensions. -/
theorem hasPrincipalDivisors_of_finiteDimensional_of_isSeparable_of_hasPrincipalDivisors
    (K F L : Type*) [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    [Algebra F L] [IsScalarTower K F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] [HasPrincipalDivisors K F] :
    HasPrincipalDivisors K L := by
  constructor
  intro f hf
  let D : Divisor K L := Finsupp.ofSupportFinite (fun w => w.ord f)
    (finite_setOf_ord_ne_zero_of_finite_extension (K := K) (F := F) hf)
  have hD (w : Place K L) : D w = w.ord f := rfl
  obtain ⟨E, hE, hdeg⟩ := HasPrincipalDivisors.exists_divisor (K := K)
    (Algebra.norm F f) (Algebra.norm_ne_zero_iff.mpr hf)
  have hpush := Divisor.pushforward_eq_of_normFormula
    Divisor.pushforwardNormFormula_of_finiteSeparable hf hD hE
  have hdegree := congrArg Divisor.degree hpush
  rw [Divisor.degree_pushforward] at hdegree
  exact ⟨D, hD, hdegree.trans hdeg⟩

end AlgebraicCurve
