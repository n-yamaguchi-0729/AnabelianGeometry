/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.JacobianVarieties.WeilPairing.Divisorial
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.JacobianVarieties.Pic0.MkEqNotMemSupport
public import Nyll.AlgebraicCurves.Places.Orders.MemRangeAlgebraMapOrdEqZeroAlgClosed
public import Nyll.AlgebraicCurves.FunctionFields.Rational.RatFuncCoordinateFromAdjoin
public import Nyll.AlgebraicCurves.Geometry.WeilReciprocityAlgClosed

import Mathlib.FieldTheory.RatFunc.IntermediateField
import Nyll.JacobianVarieties.WeilPairing.WeilDatumPairingEqPrincipalSub

/-!
# Divisorial Weil pairing data over an algebraically closed field.
-/

@[expose] public section

section ProofImplementation

namespace JacobianVarieties.Pic0.Proofs.ClosedFieldWeilData
attribute [-instance]
  AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-instance]
  AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt
  AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp]
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
attribute [-simp]
  RatFunc.denom_X_pow RatFunc.powerBasisAdjoinXPow_dim RatFunc.powerBasisAdjoinXPow_gen
  RatFunc.intDegree_X_pow RatFunc.num_X_pow
  AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
attribute [-simp]
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal

open _root_.AlgebraicCurve

noncomputable section

open _root_.AlgebraicCurve

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace WC7P
open _root_.AlgebraicCurve

/-- A rational-function coordinate with finite transcendental adjunction gives
finite dimension for its induced scalar structure. -/
theorem finite_ratFunc_of_adjoin {K F : Type*} [Field K] [Field F] [Algebra K F]
    (φ : RatFunc K →ₐ[K] F) {j : F} (hX : φ RatFunc.X = j)
    (hfd : FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F) :
    @Module.Finite (RatFunc K) F _ _ (φ.toRingHom.toAlgebra).toModule := by
  have rangeEq : φ.fieldRange = IntermediateField.adjoin K ({j} : Set F) := by
    rw [φ.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map,
      Set.image_singleton, hX]
  let coordinate := φ.equivFieldRange.trans (IntermediateField.equivOfEq rangeEq)
  let : Algebra (RatFunc K) F := φ.toRingHom.toAlgebra
  let : FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F := hfd
  refine Module.Finite.of_equiv_equiv coordinate.symm.toRingEquiv (RingEquiv.refl F) ?_
  ext a
  change (coordinate (coordinate.symm a) : F) = (a : F)
  rw [coordinate.apply_symm_apply]

end AlgebraicCurve.WC7P

open AlgebraicCurve.WC7P in
/-- A finite extension of a rational function field over an algebraically closed field admits
Weil pairing data. -/
theorem _root_.AlgebraicCurve.Pic0.nonempty_divisorialWeilPairingData_of_isAlgClosed (K F : Type*)
    [Field K]
    [Field F] [Algebra K F] [IsAlgClosed K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    [IsCurveOver K F] (n : ℕ) [NeZero n] :
    Nonempty (DivisorialWeilPairingData K F n) := by
  obtain ⟨j, hjtr, hjfd⟩ := hfg
  let : FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F := hjfd
  have notConstant : j ∉ Set.range (algebraMap K F) := by
    rintro ⟨c, rfl⟩
    exact hjtr (isAlgebraic_algebraMap c)
  obtain ⟨φ, hφX⟩ := FunctionField.exists_ratFuncAlgHom_apply_X_eq notConstant
  let : Algebra (RatFunc K) F := φ.toRingHom.toAlgebra
  let : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  let : FiniteDimensional (RatFunc K) F := finite_ratFunc_of_adjoin φ hφX hjfd
  refine DivisorialWeilPairingData.nonempty_of_moving
    (AlgebraicCurve.weilReciprocity_of_isAlgClosed K F) ?_ ?_
  · intro u _ orders
    obtain ⟨c, value⟩ :=
      Place.mem_range_algebraMap_of_forall_ord_eq_zero_of_isAlgClosed j hjtr orders
    exact ⟨c, value.symm⟩
  · intro x S
    obtain ⟨D, classEq, away⟩ := Pic0.exists_mk_eq_forall_notMem_support (x : Pic0 K F) S
    exact ⟨D, classEq, fun v _ =>
      (Place.isRational_iff_deg_eq_one v).2 (IsCurveOver.deg_eq_one_of_isAlgClosed v), away⟩

end
end JacobianVarieties.Pic0.Proofs.ClosedFieldWeilData
end ProofImplementation

attribute [-instance]
  AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward
  AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward
  AlgebraicCurve.Place.instIsLocalHomRestrictInclusion
  AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-instance]
  AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt
  AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp]
  AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
  AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber
  AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward
  AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
  AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
attribute [-simp]
  RatFunc.denom_X_pow RatFunc.powerBasisAdjoinXPow_dim RatFunc.powerBasisAdjoinXPow_gen
  RatFunc.intDegree_X_pow RatFunc.num_X_pow
  AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
