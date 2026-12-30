/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Residue.FiniteResidueFieldFiniteDimensional
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparableRationalCoordinate

/-!
# Place deg ne zero of finite Dimensional adjoin
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_deg_ne_zero_of_finiteDimensional_adjoin
attribute [-instance]
  AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

theorem _root_.AlgebraicCurve.Place.deg_ne_zero_of_finiteDimensional_adjoin {K F : Type*} [Field K]
  [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F))
      F]
    (v : AlgebraicCurve.Place K F) : v.deg ≠ 0 := by
  obtain ⟨_, _, _, _⟩ :=
    AlgebraicCurve.FunctionField.exists_finite_ratFunc_algebra_with_X_eq hx inferInstance
  let w := v.restrict (RatFunc K)
  have finiteBase : Module.Finite K w.ResidueField :=
    FiniteDimensional.of_finrank_pos
      (Nat.pos_of_ne_zero (AlgebraicCurve.RationalFunctionField.deg_ne_zero w))
  have finiteExtension : Module.Finite w.ResidueField v.ResidueField :=
    v.finite_residueField_of_finiteDimensional (F := RatFunc K)
  have : Module.Finite K v.ResidueField :=
    Module.Finite.trans w.ResidueField v.ResidueField
  exact (show 0 < Module.finrank K v.ResidueField from Module.finrank_pos).ne'

end AlgebraicCurves.Places.Proofs.Place_deg_ne_zero_of_finiteDimensional_adjoin
end ProofImplementation

attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward
  AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward
  AlgebraicCurve.Place.instIsLocalHomRestrictInclusion
  AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
