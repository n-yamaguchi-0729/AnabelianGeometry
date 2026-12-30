/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Places.Orders.OrdNegTranscendental
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.FiniteDimensionalLSpaceZero
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.AdicValuationSubLeRiemannGenus
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncIndexOfSpecialtyFinite
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.RiemannGenusBoundedIndexFinite

import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparableRationalCoordinate
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq

/-!
# Prescribing simple zeros away from one pole

The rational coordinate supplies infinitely many places by lifting the
linear primes. Approximate local parameters on a finite subset and zero
elsewhere, leaving just one place free. An extra simple zero ensures the
result is transcendental even if the requested set was empty.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Exists_place_notMem_ord_neg_and_forall_ord_eq_one
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
attribute [-simp]
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring
attribute [-simp] AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal

open AlgebraicCurve WithZero

private theorem interpolate {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F] [FiniteDimensional K (LSpace (0 : Divisor K F))]
    {g : ℤ} {D : Divisor K F} (reached : RiemannGenusReachedAt g D)
    (p : Place K F) (S : Finset (Place K F)) (free : p ∉ S) :
    ∃ f : F, (∀ v ∈ S, v.ord f = 1) ∧ ∀ v : Place K F, v ≠ p → 0 ≤ v.ord f := by
  classical
  choose t ht using fun v : Place K F => v.exists_ord_eq_one
  let a (v : Place K F) := if v ∈ S then t v else 0
  let B : Divisor K F := Finsupp.onFinset S (fun v => if v ∈ S then -2 else 0)
    (fun v nz => Classical.byContradiction fun h => nz (ite_eq_right h))
  have cut (v) : B v = if v ∈ S then -2 else 0 := Finsupp.onFinset_apply
  let U := {v : Place K F | v ≠ p}
  have bad : {v | v ∈ U ∧ ¬v.adicValuation (a v) ≤ exp (B v)}.Finite := by
    refine S.finite_toSet.subset fun v h => ?_
    by_contra outside
    apply h.2
    unfold a
    rw [ite_eq_right (show v ∉ S from outside), map_zero]
    exact zero_le
  obtain ⟨f, approx⟩ := exists_forall_adicValuation_sub_le_of_riemannGenusReachedAt
    reached U (v₀ := p) (fun h => h rfl) B a bad
  have simple (v : Place K F) (mem : v ∈ S) : v.ord f = 1 := by
    have close := approx v (fun eq => free (eq ▸ mem))
    unfold a at close
    rw [cut, ite_eq_left mem, ite_eq_left mem] at close
    have nz : t v ≠ 0 := by
      intro h
      have ht0 := ht v
      rw [h, v.ord_zero] at ht0
      exact zero_ne_one ht0
    have val := v.adicValuation_eq_exp_neg_ord nz
    rw [ht] at val
    have strict : v.adicValuation (t v - f) < v.adicValuation (t v) := by
      rw [val]
      exact close.trans_lt (exp_lt_exp.mpr (by decide))
    apply v.ord_of_valuation
    exact (congrArg v.adicValuation (sub_sub_cancel (t v) f).symm).trans
      ((Valuation.map_sub_eq_of_lt_left _ strict).trans val)
  refine ⟨f, simple, fun v hv => ?_⟩
  by_cases mem : v ∈ S
  · rw [simple v mem]
    exact zero_le_one
  have bound := approx v hv
  unfold a at bound
  rw [cut, ite_eq_right mem, ite_eq_right mem, zero_sub, Valuation.map_neg] at bound
  have integral := v.valuation_bound_iff f 0
  rw [neg_zero] at integral
  exact (integral.mp bound).elim (fun h => by rw [h, v.ord_zero]) id

theorem _root_.AlgebraicCurve.exists_place_notMem_ord_neg_and_forall_ord_eq_one
    {K : Type*} [Field K] [CharZero K] {F : Type*} [Field F] [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F] [Algebra.EssFiniteType K F]
    (T : Finset (AlgebraicCurve.Place K F)) :
    ∃ (u₀ : AlgebraicCurve.Place K F) (x : F), u₀ ∉ T ∧ u₀.ord x < 0 ∧
      (∀ v : AlgebraicCurve.Place K F, v ≠ u₀ → 0 ≤ v.ord x) ∧
      ∀ v ∈ T, v.ord x = 1 := by
  classical
  obtain ⟨t, tr, fin, sep⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  obtain ⟨_, _, _, _, _⟩ :=
    AlgebraicCurve.FunctionField.exists_finite_separable_ratFunc_algebra_with_X_eq tr fin sep
  have : Infinite (Place K (RatFunc K)) := Infinite.of_injective _
    (RationalFunctionField.placeOfPoint_injective K)
  have : Infinite (Place K F) :=
    Infinite.of_surjective (fun v : Place K F => v.restrict (RatFunc K))
      (fun w => Place.exists_restrict_eq (M := F) w)
  obtain ⟨q, _⟩ := Infinite.exists_notMem_finset T
  obtain ⟨p, free⟩ := Infinite.exists_notMem_finset (insert q T)
  have : Nonempty (Place K F) := ⟨p⟩
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := finiteDimensional_lSpace_zero K F
  have index := RationalFunctionField.indexOfSpecialtyFinite_of_ratFunc_tower K F
  obtain ⟨_, _, reached⟩ :=
    exists_riemannGenusReachedAt_of_bounded (riemannGenusBounded_of_indexFinite index)
  obtain ⟨x, simple, regular⟩ := interpolate reached p (insert q T) free
  have tx := q.transcendental_of_ord_ne_zero
    (show q.ord x ≠ 0 by rw [simple q (Finset.mem_insert_self q T)]; exact one_ne_zero)
  have := finiteDimensional_adjoin_of_transcendental t tx
  obtain ⟨r, pole⟩ := Place.exists_ord_neg_of_transcendental x tx
  have only : r = p := Classical.byContradiction fun h => pole.not_ge (regular r h)
  exact ⟨p, x, fun h => free (Finset.mem_insert_of_mem h), only ▸ pole, regular,
    fun v hv => simple v (Finset.mem_insert_of_mem hv)⟩

end AlgebraicCurves.Places.Proofs.Exists_place_notMem_ord_neg_and_forall_ord_eq_one
end ProofImplementation

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  instIsScalarTowerResidueFieldRestrictPushforward
  instAlgebraResidueFieldRestrictPushforward
  instIsLocalHomRestrictInclusion
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe
  AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply
  AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one
  AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
  AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq
  AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec
  AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq
  AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
  AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber
  AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward
  AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
  AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
  AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
attribute [-simp]
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
