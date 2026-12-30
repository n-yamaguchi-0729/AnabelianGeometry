/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparatingRationalPresentation

import Nyll.AlgebraicCurves.Places.Residue.FiniteResidueFieldFiniteDimensional
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite degree strata over a finite field

Finite places on the rational line are encoded by bounded coefficient vectors.
Finiteness of the residue extension (Stacks Project, Tag 0ASH) ensures
a positive inertia degree,
  so restriction preserves the degree bound. Each restriction fibre is finite.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_finite_setOf_deg_eq

open _root_.AlgebraicCurve
open _root_.IsDedekindDomain
open _root_.Polynomial
open _root_.IntermediateField

open scoped Polynomial

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace Place
open _root_.AlgebraicCurve.Place
namespace FiniteSetOfDegEqAux
open _root_.AlgebraicCurve.Place
open _root_.AlgebraicCurve

theorem finite_setOf_natDegree_le (K : Type*) [Field K] [Finite K] (d : ℕ) :
    {g : K[X] | g.natDegree ≤ d}.Finite := by
  let code : K[X] → Fin (d + 1) → K := fun g i => g.coeff i
  refine Set.Finite.of_injOn (f := code) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro g hg h hh same
  change g.natDegree ≤ d at hg
  change h.natDegree ≤ d at hh
  ext n
  by_cases hn : n ≤ d
  · exact congrFun same ⟨n, Nat.lt_succ_of_le hn⟩
  · have large := lt_of_not_ge hn
    rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt large),
      coeff_eq_zero_of_natDegree_lt (hh.trans_lt large)]

theorem finite_heightOneSpectrum_of_deg_eq (K : Type*) [Field K] [Finite K] (d : ℕ) :
    {w : HeightOneSpectrum K[X] |
      (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).deg = d}.Finite := by
  let generator : HeightOneSpectrum K[X] → K[X] :=
    fun w => Submodule.IsPrincipal.generator w.asIdeal
  have span (w : HeightOneSpectrum K[X]) : w.asIdeal = Ideal.span {generator w} :=
    (Ideal.span_singleton_generator w.asIdeal).symm
  refine Set.Finite.of_injOn (f := generator) ?_ ?_ (finite_setOf_natDegree_le K d)
  · intro w hw
    exact ((RationalFunctionField.deg_ofHeightOneSpectrum K (span w)).symm.trans hw).le
  · intro u _ v _ same
    apply HeightOneSpectrum.ext
    rw [span u, span v, same]

theorem finite_setOf_ratFunc_place_deg_eq (K : Type*) [Field K] [Finite K] (d : ℕ) :
    {v : Place K (RatFunc K) | v.deg = d}.Finite := by
  classical
  let finitePlace : HeightOneSpectrum K[X] → Place K (RatFunc K) := Place.ofHeightOneSpectrum
  have affine := (finite_heightOneSpectrum_of_deg_eq K d).image finitePlace
  refine (affine.insert (RationalFunctionField.placeInfty K)).subset ?_
  intro v hv
  rcases RationalFunctionField.eq_ofHeightOneSpectrum_or_eq_placeInfty v with ⟨w, hw⟩ | h
  · change v.deg = d at hv
    rw [hw] at hv
    exact Or.inr ⟨w, hv, hw.symm⟩
  · exact Or.inl h

theorem exists_ratFunc_intermediate (K F : Type*) [Field K] [Finite K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] :
    ∃ (_ : Algebra (RatFunc K) F) (_ : IsScalarTower K (RatFunc K) F)
      (_ : Algebra.IsIntegral (RatFunc K) F), Module.Finite (RatFunc K) F := by
  refine (IsCurveOver.exists_separating_ratFunc_algebra (K := K) (F := F)).elim ?_
  rintro structureMap ⟨tower, finite, _⟩
  exact ⟨structureMap, tower, Algebra.IsIntegral.of_finite (RatFunc K) F, finite⟩

private theorem finite_bounded_line (K : Type*) [Field K] [Finite K] (d : ℕ) :
    {v : Place K (RatFunc K) | v.deg ≤ d}.Finite := by
  refine Set.Finite.of_finite_fibers (fun v : Place K (RatFunc K) => v.deg) ?_ ?_
  · refine (Finset.range (d + 1)).finite_toSet.subset ?_
    rintro _ ⟨v, hv, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hv)
  · intro n _
    exact (finite_setOf_ratFunc_place_deg_eq K n).subset fun _ h => h.2

/-- A finite cover of the rational line has finitely many places of bounded
degree whenever principal divisors have finite support. -/
theorem finite_bounded_cover (K F : Type*) [Field K] [Finite K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    [HasPrincipalDivisors K F] (d : ℕ) : {w : Place K F | w.deg ≤ d}.Finite := by
  refine Set.Finite.of_finite_fibers (fun w : Place K F => w.restrict (RatFunc K)) ?_ ?_
  · refine (finite_bounded_line K d).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    have pos := w.inertiaDeg_pos_of_finiteDimensional (F := RatFunc K)
    calc
      (w.restrict (RatFunc K)).deg ≤ (w.restrict (RatFunc K)).deg * w.inertiaDeg (RatFunc K) :=
        Nat.le_mul_of_pos_right _ pos
      _ = w.deg := w.deg_restrict_mul_inertiaDeg (F := RatFunc K)
      _ ≤ d := hw
  · intro u _
    exact (Place.restrict_fiber_finite (F' := F) u).subset fun _ h => h.2

end AlgebraicCurve.Place.FiniteSetOfDegEqAux

open AlgebraicCurve.Place.FiniteSetOfDegEqAux in
theorem _root_.AlgebraicCurve.Place.finite_setOf_deg_eq
    (K F : Type*) [Field K] [Finite K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] (d : ℕ) :
    {v : Place K F | v.deg = d}.Finite := by
  obtain ⟨coord, tower, integral, finite⟩ := exists_ratFunc_intermediate K F
  refine (finite_bounded_cover K F d).subset ?_
  intro w hw
  exact (show w.deg = d from hw).le
end AlgebraicCurves.Places.Proofs.Place_finite_setOf_deg_eq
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
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Place.differentialCoeff_zero
  AlgebraicCurve.Place.differentialCoeff_dCoord
