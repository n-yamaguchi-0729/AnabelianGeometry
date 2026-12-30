/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.CanonicalDivisorGenusRiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.RROpensEffectiveSubAddSmulSingleMemPrincipal

import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardDegree

/-!
# Representing degree-zero divisor classes by lists of points
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs.Exists_list_isPrincipal_sub_sum_single_sub_smul_single
open _root_.IsDedekindDomain.HeightOneSpectrum in
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK
  AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar
  AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  instIsScalarTowerResidueFieldRestrictPushforward
  instAlgebraResidueFieldRestrictPushforward
  instIsLocalHomRestrictInclusion
  kw_ffgc_finiteDimensional_adicCompletion
  kw_ffgc_isScalarTower_integersIntegersCompletion
  ModularCurve.KwF4gRRTate.instAlgebraKAdicCompletionIntegers
  kw_ffgc_continuousSMul_adicCompletionComap
  kw_ffgc_isScalarTower_integersCompletionCompletion
  instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal
  AlgebraicCurve.instHasCanonicalLocalResidueK
  AlgebraicCurve.instHasLocalResidue
  AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver
  AlgebraicCurve.HasSeparableResidue.of_perfectField
  instIsLocalHom_restrictSubringHom
  AlgebraicCurve.instHasCanonicalLocalResidueKStar
  ModularCurve.KwNo6Pin.isLocalRing_completion
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
attribute [-simp] AlgebraicCurve.Place.differentialCoeff_zero
  AlgebraicCurve.Place.differentialCoeff_dCoord
  AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec
  AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe
  AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq
  AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
  AlgebraicCurve.Place.adicCompletionComapIntegers_coe
  AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec
  AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring
  ModularCurve.Lg37.Lg37CompletionSection.mk.injEq
  AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq
  AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq
  ModularCurve.Lg37.Lg37CompletionSection.mk.sizeOf_spec
  AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec
  AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
  AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one

universe u v

open _root_.AlgebraicCurve

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace FFRepGlue
open _root_.AlgebraicCurve

variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]


theorem exists_list_sum_single_eq (hdeg : ∀ v : Place K F, v.deg = 1) :
    ∀ E : Divisor K F, 0 ≤ E →
      ∃ l : List (Place K F), (l.map fun v => Finsupp.single v (1 : ℤ)).sum = E ∧ (l.length : ℤ) =
        Divisor.degree E := by
  classical
  intro E hE
  let point : Place K F → Divisor K F := fun p => Finsupp.single p 1
  have expand (S : Finset (Place K F)) :
      ∃ l : List (Place K F), (l.map point).sum = ∑ p ∈ S, Finsupp.single p (E p) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[], by rw [Finset.sum_empty, List.map_nil, List.sum_nil]⟩
    | @insert p S hp ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨List.replicate (E p).toNat p ++ l, ?_⟩
      rw [List.map_append, List.sum_append, hl, Finset.sum_insert hp, List.map_replicate,
        List.sum_replicate, ← natCast_zsmul, Int.toNat_of_nonneg (show 0 ≤ E p from hE p)]
      exact congrArg (· + ∑ q ∈ S, Finsupp.single q (E q)) (Finsupp.smul_single_one p (E p))
  have count (l : List (Place K F)) : (l.length : ℤ) = Divisor.degree (l.map point).sum := by
    induction l with
    | nil => rw [List.length_nil, Nat.cast_zero, List.map_nil, List.sum_nil, map_zero]
    | cons p l ih =>
      have hp : Divisor.degree (point p) = 1 := by
        rw [show point p = Finsupp.single p (1 : ℤ) from rfl, Divisor.degree_single,
          hdeg, Nat.cast_one, mul_one]
      rw [List.length_cons, Nat.cast_succ, List.map_cons, List.sum_cons, map_add, hp, ih, add_comm]
  obtain ⟨l, hl⟩ := expand E.support
  have reconstruct : (l.map point).sum = E := hl.trans (Finsupp.sum_single E)
  exact ⟨l, reconstruct, (count l).trans (congrArg Divisor.degree reconstruct)⟩

end AlgebraicCurve.FFRepGlue

open AlgebraicCurve.FFRepGlue in
theorem _root_.AlgebraicCurve.exists_list_isPrincipal_sub_sum_single_sub_smul_single
    {K : Type u} [Field K] [IsAlgClosed K] {F : Type v} [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (v₀ : Place K F) (D : Divisor K F) (hD : Divisor.degree D = 0) :
    ∃ l : List (Place K F),
      Divisor.IsPrincipal
        (D - ((l.map fun v => Finsupp.single v (1 : ℤ)).sum - (l.length : ℤ) • Finsupp.single v₀
          1)) := by
  have one : ∀ p : Place K F, p.deg = 1 := IsCurveOver.deg_eq_one_of_isAlgClosed
  obtain ⟨W, g, rr⟩ := AlgebraicCurve.exists_canonicalDivisor_genus_riemannRoch K F
  obtain ⟨E, effective, equivalent⟩ :=
    AlgebraicCurve.RROpens.exists_effective_sub_add_smul_single_mem_principal
      g W rr v₀ (one v₀) D hD
  have deg := Divisor.mem_degZero.mp (Divisor.principal_le_degZero equivalent)
  rw [map_sub, map_add, hD, zero_add, map_zsmul, Divisor.degree_single, one,
    Nat.cast_one, mul_one, smul_eq_mul, mul_one, sub_eq_zero] at deg
  obtain ⟨l, value, size⟩ := exists_list_sum_single_eq one E (fun p => effective p)
  refine ⟨l, Divisor.mem_principal.mp ?_⟩
  rw [value, size, deg]
  have rearrange : D - (E - (g : ℤ) • Finsupp.single v₀ 1) =
      -(E - (D + (g : ℤ) • Finsupp.single v₀ 1)) := by
    rw [neg_sub, sub_eq_add_neg D, neg_sub, sub_eq_add_neg, sub_eq_add_neg, add_assoc]
  rw [rearrange]
  exact Divisor.principal.neg_mem equivalent

end AlgebraicCurves.Divisors.Proofs.Exists_list_isPrincipal_sub_sum_single_sub_smul_single
end ProofImplementation
