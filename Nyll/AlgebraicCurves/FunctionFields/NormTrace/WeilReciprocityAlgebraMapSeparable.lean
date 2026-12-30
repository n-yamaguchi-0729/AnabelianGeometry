/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Divisors.Norm.PushforwardDivSeparable
public import Nyll.AlgebraicCurves.Places.NormTrace.OrdNormEqSumFiberOverSeparable
public import Nyll.AlgebraicCurves.Divisors.Maps.EvaluationMaps
import Nyll.AlgebraicCurves.Divisors.Maps.MapSupport
import Nyll.AlgebraicCurves.Divisors.Norm.PushforwardNormFormulaSeparable

/-! # Weil reciprocity on the image of a principal divisor -/

@[expose] public section

namespace AlgebraicCurve

theorem weilReciprocity_algebraMap_of_isSeparable {K F F' : Type*} [Field K]
  [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [HasPrincipalDivisors K F]
  [HasPrincipalDivisors K F'] (hbase : WeilReciprocity K F) {f : F'} {g : F} (hf : f ≠ 0) (hg : g ≠
  0) (Df Dg : Divisor K F') (hDf : ∀ w : Place K F', Df w = w.ord f) (hDg : ∀ w : Place K F', Dg w
  = w.ord (algebraMap F F' g)) (hdisj : ∀ w : Place K F', w.ord f = 0 ∨ w.ord (algebraMap F F' g) =
  0) (hratf : ∀ w ∈ Df.support, Place.IsRational w) (hratF : ∀ v : Place K F, v.IsRational)
  (hratfib : ∀ v : Place K F, v.ord g ≠ 0 → ∀ w ∈ v.fiber F', Place.IsRational w) : Divisor.evalFun
  f Dg = Divisor.evalFun (algebraMap F F' g) Df := by
  classical
  obtain ⟨E, coeff, _⟩ := HasPrincipalDivisors.exists_divisor (K := K) g hg
  have pull : Dg = Divisor.pullback F' E :=
    Finsupp.ext fun w => (hDg w).trans (Divisor.pullback_apply_eq_ord (F' := F') coeff w).symm
  have regular (w : Place K F') (hw : w ∈ Df.support) : (w.restrict F).ord g = 0 := by
    have nz : w.ord f ≠ 0 := by
      rw [← hDf w]
      exact Finsupp.mem_support_iff.mp hw
    have zero := (hdisj w).resolve_left nz
    rw [w.ord_restrict (F := F) g] at zero
    exact (mul_eq_zero.mp zero).resolve_left
      (Int.natCast_ne_zero.mpr (w.ramificationIndex_pos (F := F)).ne')
  have away (v : Place K F) (hv : v ∈ E.support) : v.ord g ≠ 0 := by
    rw [← coeff v]
    exact Finsupp.mem_support_iff.mp hv
  have units (v : Place K F) (hv : v ∈ E.support) (w : Place K F') (hw : w ∈ v.fiber F') :
      w.ord f = 0 := by
    by_contra bad
    have mem : w ∈ Df.support := Finsupp.mem_support_iff.mpr ((hDf w).symm ▸ bad)
    apply away v hv
    rw [← Place.mem_fiber.mp hw]
    exact regular w mem
  have normDiv : ∀ v : Place K F, Divisor.pushforward F Df v = v.ord (Algebra.norm F f) :=
    Divisor.pushforwardNormFormula_of_finiteSeparable (F := F) f hf Df hDf
  have separate (v : Place K F) : v.ord (Algebra.norm F f) = 0 ∨ v.ord g = 0 := by
    rw [← normDiv v]
    by_cases zero : Divisor.pushforward F Df v = 0
    · exact Or.inl zero
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp
      (Divisor.support_pushforward_subset (F := F) Df (Finsupp.mem_support_iff.mpr zero))
    exact Or.inr (regular w hw)
  rw [pull, Divisor.evalFun_algebraMap_pushforward hg Df hratf (fun w _ => hratF _) regular,
    Divisor.evalFun_pullback hf E (fun v _ => hratF v) (fun v hv => hratfib v (away v hv)) units]
  exact hbase (Algebra.norm F f) g (Divisor.pushforward F Df) E
    (Algebra.norm_ne_zero_iff.mpr hf) hg normDiv coeff separate (fun v _ => hratF v)
      (fun v _ => hratF v)

end AlgebraicCurve

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
