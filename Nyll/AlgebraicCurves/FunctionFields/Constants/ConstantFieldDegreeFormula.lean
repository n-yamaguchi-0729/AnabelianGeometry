/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.ConstantExtension.RamificationIndexForgetConstantsEqOneAdjoinRangeEqTop
public import Nyll.AlgebraicCurves.Places.ConstantExtension.SumDegFiberConstantsEqDeg

/-!
# Degree after extending constants

Compare the two additive maps out of the divisor group on a multiple
of a point. The fibre degree identity accounts for the residue fields
and unramifiedness accounts for the multiplicities.
-/

@[expose] public section

open AlgebraicCurve

theorem _root_.AlgebraicCurve.constantFieldDegreeFormula_of_isConstantFieldExtension_of_isCurveOver
    {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [PerfectField K] [Algebra.IsAlgebraic K K'] [Algebra.IsIntegral F F']
    [Algebra.EssFiniteType K F] [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K' F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range) :
    AlgebraicCurve.ConstantFieldDegreeFormula K K' F F' := by
  classical
  have : Algebra.IsSeparable K K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : HasPrincipalDivisors K' F' := IsCurveOver.hasPrincipalDivisors
  let pull : Divisor K F →+ Divisor K' F' := Divisor.pullbackConstants K' F'
  have agree : Divisor.degree.comp pull = Divisor.degree := by
    apply Finsupp.addHom_ext
    intro v n
    change Divisor.degree (Divisor.pullbackConstants K' F' (Finsupp.single v n)) =
      Divisor.degree (Finsupp.single v n)
    rw [Divisor.pullbackConstants_single, map_sum, Divisor.degree_single,
      ← Place.sum_deg_fiberConstants_eq_deg_of_isCurveOver hgen hconst v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Divisor.degree_single,
      Place.ramificationIndex_forgetConstants_eq_one_of_isConstantFieldExtension hgen hconst w,
      Nat.cast_one, mul_one]
  exact ⟨DFunLike.congr_fun agree⟩
