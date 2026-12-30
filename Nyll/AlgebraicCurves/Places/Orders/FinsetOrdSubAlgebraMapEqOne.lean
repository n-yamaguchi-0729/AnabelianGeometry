/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Places.Differentials.DifferentialOrder
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
public import Nyll.AlgebraicCurves.Places.Orders.SeparableAdjoinOrdEqOne
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonnegSeparable
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SumOrdDiffDLeTwoMulGenusFF
import Nyll.AlgebraicCurves.Places.Ramification.FiniteRamification
import Nyll.AlgebraicCurves.Places.Rational.RatFuncDegreeEqZeroEqOrdAlgebraMap
import Nyll.AlgebraicCurves.Places.RingEquiv

import Nyll.AlgebraicCurves.Places.Restriction.OrdRestrictAlongEqNatCardAlgHom
import Nyll.AlgebraicCurves.Places.Differentials.OrdSubOneLeOrdDiffDPerfectField

/-!
# Exceptional finite values of a separating function

Each ramified place accounts for at most one value. The base place at
that value is the linear prime in the simple transcendental extension.
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_exists_finset_forall_ord_sub_algebraMap_eq_one_of_ord_pos
open _root_.AlgebraicCurve.Place in
open _root_.IsDedekindDomain.HeightOneSpectrum in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  instIsScalarTowerResidueFieldRestrictPushforward
  instAlgebraResidueFieldRestrictPushforward
  instIsLocalHomRestrictInclusion
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0
  AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor
  AlgebraicCurve.Pic0.instModuleZModTorsion
  AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace
  AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion
  AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0
  AlgebraicCurve.SemilinearAut.instSMulTorsion
  AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace
  AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion
  AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
  AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK
  AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar
  kw_ffgc_finiteDimensional_adicCompletion
  kw_ffgc_isScalarTower_integersIntegersCompletion
  ModularCurve.KwF4gRRTate.instAlgebraKAdicCompletionIntegers
  kw_ffgc_continuousSMul_adicCompletionComap
  kw_ffgc_isScalarTower_integersCompletionCompletion
  instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal
attribute [-instance] AlgebraicCurve.instHasCanonicalLocalResidueK
   AlgebraicCurve.instHasLocalResidue
  AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver
  AlgebraicCurve.HasSeparableResidue.of_perfectField
  AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom
  AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.KwNo6Pin.isLocalRing_completion
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
  AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber
  AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward
  AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
  AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
  AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence
  AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv
  AlgebraicCurve.SemilinearAut.smul_def
attribute [-simp] AlgebraicCurve.SemilinearAut.smul_single
  AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv
  AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut
  AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul
  AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom
  AlgebraicCurve.SemilinearAut.baseAut_mul
  AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply
  AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul
  AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul
attribute [-simp] AlgebraicCurve.Place.differentialCoeff_zero
  AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.mulAdele_apply
  AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one
  AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe
  AlgebraicCurve.mulAdele_one AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec
  AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq
  AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec
  AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq
  AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
  AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one
  AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec
  AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe
  AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq
  AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec
  AlgebraicCurve.Place.adicCompletionComapIntegers_coe
  AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec
  AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring
  ModularCurve.Lg37.Lg37CompletionSection.mk.injEq
attribute [-simp] AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq
  AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq
  ModularCurve.Lg37.Lg37CompletionSection.mk.sizeOf_spec
  AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec
  AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule

open AlgebraicCurve KaehlerDifferential

namespace CritFin

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem diffCoeff_eq_of_eq_smul {t : F} (hDt : D K F t ≠ 0) {ω : Ω[F⁄K]} {g : F}
    (h : ω = g • D K F t) : Place.diffCoeff t ω = g := by
  apply smul_left_injective F hDt
  exact (Place.diffCoeff_smul_D ⟨g, h⟩).trans h

theorem eq_of_ord_sub_algebraMap_pos (w : Place K F) {x : F} {a b : K}
    (ha : 0 < w.ord (x - algebraMap K F a)) (hb : 0 < w.ord (x - algebraMap K F b)) : a = b := by
  have van := (w.vanishesAt_iff.mpr (.inr hb)).sub (w.vanishesAt_iff.mpr (.inr ha))
  rw [sub_sub_sub_cancel_left, ← map_sub, w.vanishesAt_iff, w.ord_algebraMap] at van
  exact sub_eq_zero.mp ((map_eq_zero_iff _ (algebraMap K F).injective).mp
    (van.resolve_right (lt_irrefl _)))

variable [PerfectField K]

theorem exists_coeff_ord_ge (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (w : Place K F) {s : F} {e : ℕ} (hords : w.ord s = (e : ℤ)) :
    ∃ g : F, D K F s = g • D K F w.orderUniformizer ∧ (g = 0 ∨ (e : ℤ) - 1 ≤ w.ord g) := by
  rcases eq_or_ne (D K F s) 0 with zero | nz
  · exact ⟨0, by rw [zero, zero_smul], .inl rfl⟩
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  have reconstruction := Place.diffCoeff_smul_D_of_ord_eq_one x w
    (w.ord_uniformizer) (D K F s)
  refine ⟨_, reconstruction.symm, .inr ?_⟩
  rw [← hords]
  exact Place.ord_sub_one_le_ordDiff_D_of_perfectField x w nz

theorem one_le_ordDiff_D (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (hx : Transcendental K x) [Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F]
    (w : Place K F) {a : K} (h2 : 2 ≤ w.ord (x - algebraMap K F a)) :
    1 ≤ w.ordDiff (D K F x) := by
  have shift : D K F (x - algebraMap K F a) = D K F x := by
    rw [Derivation.map_sub, Derivation.map_algebraMap, sub_zero]
  have nz := KaehlerDifferential.D_ne_zero_of_transcendental K x hx
  have bound := Place.ord_sub_one_le_ordDiff_D_of_perfectField x w
    (f := x - algebraMap K F a) (by rw [shift]; exact nz)
  rw [shift] at bound
  omega

end CritFin

open AlgebraicCurves.Places.Proofs in
open Place_ord_restrictAlong_eq_natCard_algHom_of_isGalois.ProofAuxKcA.HilbertB in
open CritFin in
theorem _root_.AlgebraicCurve.Place.exists_finset_forall_ord_sub_algebraMap_eq_one_of_ord_pos
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [IsCurveOver K F]
    (x : F) (hx : Transcendental K x)
    (hfd : FiniteDimensional ↥(IntermediateField.adjoin K ({x} : Set F)) F)
    (hsep : Algebra.IsSeparable ↥(IntermediateField.adjoin K ({x} : Set F)) F) :
    ∃ C : Finset K, ∀ c : K, c ∉ C → ∀ v : AlgebraicCurve.Place K F,
      0 < v.ord (x - algebraMap K F c) → v.ord (x - algebraMap K F c) = 1 := by
  classical
  let E := IntermediateField.adjoin K ({x} : Set F)
  have : FiniteDimensional E F := hfd
  have : Algebra.IsSeparable E F := hsep
  have : Algebra.IsIntegral E F := Algebra.IsIntegral.of_finite E F
  let exceptional := {w : Place K F | w.ramificationIndex E ≠ 1}
  let values (w : Place K F) := {c : K | 0 < w.ord (x - algebraMap K F c)}
  have finite : exceptional.Finite :=
    finite_setOf_ramificationIndex_ne_one (K := K) (F := E) (F' := F)
  have bad : (⋃ w ∈ exceptional, values w).Finite :=
    finite.biUnion fun w _ => Set.Subsingleton.finite fun _ ha _ hb =>
      eq_of_ord_sub_algebraMap_pos w ha hb
  refine ⟨bad.toFinset, fun c hc w pos => ?_⟩
  have unramified : w.ramificationIndex E = 1 := by
    by_contra ne
    exact hc (bad.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨ne, pos⟩⟩))
  have base := (restrict_eq_basePlace x hx w c pos).2
  let t : E := IntermediateField.AdjoinSimple.gen K x - algebraMap K E c
  change (w.restrict E).ord t = 1 at base
  change w.ord (algebraMap E F t) = 1
  rw [w.ord_restrict, unramified, base, Nat.cast_one, one_mul]

end AlgebraicCurves.Places.Proofs.Place_exists_finset_forall_ord_sub_algebraMap_eq_one_of_ord_pos
end ProofImplementation
