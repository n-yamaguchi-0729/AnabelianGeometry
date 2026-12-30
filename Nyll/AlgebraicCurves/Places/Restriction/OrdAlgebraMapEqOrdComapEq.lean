/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.Places.ConstantExtension.RamificationIndexForgetConstantsEqOneAdjoinRangeEqTop

/-! # Transports orders through separable constant extension using integral generation -/

@[expose] public section

open AlgebraicCurve

theorem
  _root_.AlgebraicCurve.Place.ord_algebraMap_eq_ord_of_comap_eq_of_isSeparable_of_adjoin_eq_top
    {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra F F'] [Algebra k' F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [Algebra.IsAlgebraic k k'] [Algebra.IsSeparable k k']
    (hgen : Algebra.adjoin F (Set.range (algebraMap k' F')) = ⊤)
    (x : Place k F) (x' : Place k' F')
    (hx : x'.toValuationSubring.comap (algebraMap F F') = x.toValuationSubring) :
    ∀ f : F, x'.ord (algebraMap F F' f) = x.ord f := by
  have generators : ∀ y ∈ Set.range (algebraMap k' F'), IsIntegral F y := by
    rintro _ ⟨c, rfl⟩
    have alg : IsAlgebraic k c := Algebra.IsAlgebraic.isAlgebraic c
    exact (alg.algHom (IsScalarTower.toAlgHom k k' F')).isIntegral.tower_top
  have integral := (Subalgebra.isIntegral_iff _).mp (Algebra.IsIntegral.adjoin generators)
  rw [hgen] at integral
  have : Algebra.IsIntegral F F' := ⟨fun y => integral y Algebra.mem_top⟩
  let W := x'.forgetConstants (K := k)
  have base : W.restrict F = x := Place.ext hx
  have index : W.ramificationIndex F = 1 :=
    Place.ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top (K := k) hgen x'
  intro f
  calc
    _ = (W.ramificationIndex F : ℤ) * (W.restrict F).ord f := W.ord_restrict f
    _ = x.ord f := by rw [base, index, Nat.cast_one, one_mul]

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  instIsScalarTowerResidueFieldRestrictPushforward
  instAlgebraResidueFieldRestrictPushforward
  instIsLocalHomRestrictInclusion
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Pic.baseChange_mk
  AlgebraicCurve.Place.forgetConstants_toValuationSubring
  AlgebraicCurve.Place.constantFieldEquiv_symm_apply AlgebraicCurve.Place.ord_forgetConstants
  AlgebraicCurve.Place.extendConstants_toValuationSubring
  AlgebraicCurve.Place.constantFieldEquiv_apply_toValuationSubring
  AlgebraicCurve.Place.mem_fiberConstants AlgebraicCurve.Place.restrictConstants_toValuationSubring
  AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
  AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber
  AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward
  AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
  AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
