/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.TwoMulGenusFFSubTwoEqSeparable
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFRatFuncEqZeroAlgClosed

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.Ring

/-! # Total tame ramification over a genus-zero base -/

@[expose] public section

namespace AlgebraicCurve

/-- For a base of genus zero the entire correction term is determined by the
degree of the extension and the genus upstairs. -/
theorem finsum_ramificationIndex_of_genus_zero
    {K E L : Type*} [Field K] [IsAlgClosed K] [Field E] [Field L]
    [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [FiniteDimensional E L] [Algebra.IsSeparable E L]
    {x : E} (hx : Transcendental K x)
    (finite : FiniteDimensional (IntermediateField.adjoin K ({x} : Set E)) E)
    (genus : genusFF K E = 0)
    (tame : ∀ w : Place K L, (w.ramificationIndex E : K) ≠ 0) :
    ∑ᶠ w : Place K L, ((w.ramificationIndex E : ℤ) - 1) =
      2 * (genusFF K L : ℤ) - 2 + 2 * (Module.finrank E L : ℤ) := by
  rw [two_mul_genusFF_sub_two_eq_of_isSeparable_of_tame (K := K) (F := E) (F' := L)
    ⟨x, hx, finite⟩ tame, genus, Nat.cast_zero]
  ring

end AlgebraicCurve

namespace AlgebraicCurves.Places.Proofs.Finsum_ramificationIndex_ratFunc_sub_one_eq_of_tame

open _root_.AlgebraicCurve

namespace AlgebraicCurve.RiemannHurwitzLine

universe u v

theorem finiteDimensional_adjoin_X (K : Type u) [Field K] :
    FiniteDimensional (IntermediateField.adjoin K ({RatFunc.X} : Set (RatFunc K))) (RatFunc K) := by
  apply FiniteDimensional.of_finrank_pos
  rw [RatFunc.adjoin_X, IntermediateField.finrank_top]
  exact Nat.zero_lt_one

theorem main
    {K : Type u} [Field K] [IsAlgClosed K]
    {F : Type v} [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] [Algebra.IsSeparable (RatFunc K) F]
    (htame : ∀ w : Place K F, ((w.ramificationIndex (RatFunc K) : ℕ) : K) ≠ 0) :
    ∑ᶠ w : Place K F, ((w.ramificationIndex (RatFunc K) : ℤ) - 1)
      = 2 * (genusFF K F : ℤ) - 2 + 2 * (Module.finrank (RatFunc K) F : ℤ) := by
  exact _root_.AlgebraicCurve.finsum_ramificationIndex_of_genus_zero
    (RatFunc.transcendental_X (K := K)) (finiteDimensional_adjoin_X K)
    (_root_.AlgebraicCurve.genusFF_ratFunc_eq_zero_of_isAlgClosed K) htame

end AlgebraicCurve.RiemannHurwitzLine

theorem _root_.AlgebraicCurve.finsum_ramificationIndex_ratFunc_sub_one_eq_of_tame
    {K : Type*} [Field K] [IsAlgClosed K]
    {F : Type*} [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] [Algebra.IsSeparable (RatFunc K) F]
    (htame : ∀ w : Place K F, ((w.ramificationIndex (RatFunc K) : ℕ) : K) ≠ 0) :
    ∑ᶠ w : Place K F, ((w.ramificationIndex (RatFunc K) : ℤ) - 1)
      = 2 * (genusFF K F : ℤ) - 2 + 2 * (Module.finrank (RatFunc K) F : ℤ) :=
  AlgebraicCurve.RiemannHurwitzLine.main htame
end AlgebraicCurves.Places.Proofs.Finsum_ramificationIndex_ratFunc_sub_one_eq_of_tame
