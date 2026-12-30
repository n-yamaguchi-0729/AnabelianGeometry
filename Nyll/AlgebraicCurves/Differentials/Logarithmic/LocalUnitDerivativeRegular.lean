/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry

/-!
# Local Unit Derivative Regular of is Curve Over
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Differentials.Proofs.LocalUnitDerivativeRegularCurve
open _root_.AlgebraicCurve.Place in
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
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
  AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber
  AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward
  AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
  AlgebraicCurve.Pic0.coe_pullbackDegZeroHom

open _root_.AlgebraicCurve

/-- Differentiation in a local coordinate preserves the valuation ring. -/
theorem _root_.AlgebraicCurve.Place.differentialCoeff_D_mem_of_mem
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (v : Place K F) [v.DCoordGenerates] {x : F} (hx : x ∈ v.toValuationSubring) :
    v.differentialCoeff (KaehlerDifferential.D K F x) ∈ v.toValuationSubring := by
  have : Nontrivial Ω[F⁄K] :=
    Module.nontrivial_of_finrank_eq_succ (IsCurveOver.finrank_kaehler (K := K) (F := F))
  obtain ⟨a, ha, eq⟩ := exists_mem_D_eq_smul_D_of_isCurveOver v v.ord_uniformizer hx
  have coeff : v.differentialCoeff (KaehlerDifferential.D K F x) = a :=
    v.differentialCoeff_unique eq
  exact coeff.symm ▸ ha

namespace AlgebraicCurve
open _root_.AlgebraicCurve

theorem differentialCoeff_D_unit_eq_zero_or_ord_nonneg {K : Type*} {F' : Type*} [Field K] [Field
  F'] [Algebra K F']
    [PerfectField K] [Algebra.EssFiniteType K F'] [IsCurveOver K F'] [∀ w : Place K F',
      w.DCoordGenerates] :
    ∀ (w : Place K F') (u : F'), u ≠ 0 → w.ord u = 0 →
      w.differentialCoeff (KaehlerDifferential.D K F' u) = 0
        ∨ 0 ≤ w.ord (w.differentialCoeff (KaehlerDifferential.D K F' u)) := by
  intro w u _hu h0
  have mem := w.mem_toValuationSubring_of_ord_nonneg h0.ge
  exact Or.inr (w.ord_nonneg_of_mem (w.differentialCoeff_D_mem_of_mem mem))

end AlgebraicCurve

open _root_.AlgebraicCurve
  _root_.AlgebraicCurves.Differentials.Proofs.LocalUnitDerivativeRegularCurve.AlgebraicCurve in
theorem _root_.AlgebraicCurve.localUnitDerivativeRegular_of_isCurveOver {K : Type*} {F' : Type*}
  [Field K] [Field F'] [Algebra K F']
    [PerfectField K] [Algebra.EssFiniteType K F'] [IsCurveOver K F'] [∀ w : Place K F',
      w.DCoordGenerates] :
    ∀ (w : Place K F') (u : F'), u ≠ 0 → w.ord u = 0 →
      w.differentialCoeff (KaehlerDifferential.D K F' u) = 0
        ∨ 0 ≤ w.ord (w.differentialCoeff (KaehlerDifferential.D K F' u)) :=
  AlgebraicCurve.differentialCoeff_D_unit_eq_zero_or_ord_nonneg
end AlgebraicCurves.Differentials.Proofs.LocalUnitDerivativeRegularCurve
end ProofImplementation
