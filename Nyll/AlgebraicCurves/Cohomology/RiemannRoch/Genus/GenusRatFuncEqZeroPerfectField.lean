/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.Differentials.Maps.OrdDifferentialMapEq
public import Nyll.AlgebraicCurves.Differentials.Residues.RationalSimplePoles
public import Nyll.AlgebraicCurves.Divisors.Principal.InstHasCanonicalDivisorRatFuncPerfectField

/-! # The canonical class of the rational function field

The two local order formulas already used for rational residues specify the
entire divisor of dX. The canonical class is unchanged by varying the form.
-/

public section

open AlgebraicCurve AlgebraicCurve.RationalFunctionField KaehlerDifferential
open AlgebraicCurves.Differentials.Residues.Proofs.RationalSimplePoles.AlgebraicCurve

namespace AlgebraicCurve

variable (K : Type*) [Field K] [PerfectField K] [IsCurveOver K (RatFunc K)]

omit [PerfectField K] [IsCurveOver K (RatFunc K)] in
private theorem rationalFiniteType : Algebra.EssFiniteType K (RatFunc K) := by
  have : Algebra.EssFiniteType (Polynomial K) (RatFunc K) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (Polynomial K))
  exact Algebra.EssFiniteType.comp K (Polynomial K) (RatFunc K)

theorem rational_coordinate_divisor [HasCanonicalDivisor (K := K) (F := RatFunc K)]
    [DecidableEq (RatFunc K)] :
    canonicalDivisorOf (dX_ne_zero K) = Finsupp.single (placeInfty K) (-2) := by
  have := rationalFiniteType K
  have : ∀ v : Place K (RatFunc K), v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  symm
  apply canonicalDivisorOf_unique
  intro v
  by_cases h : v = placeInfty K
  · subst v
    rw [Finsupp.single_eq_same, ordDifferential_dX_placeInfty_of_perfectField K]
  rw [Finsupp.single_eq_of_ne h]
  exact (p1DifferentialCoeffUnitFinite_dX_of_perfectField K v h).symm

theorem rational_canonical_degree [HasCanonicalDivisor (K := K) (F := RatFunc K)]
    {ω : Ω[RatFunc K⁄K]} (hω : ω ≠ 0) : Divisor.degree (canonicalDivisorOf hω) = -2 := by
  classical
  have := rationalFiniteType K
  have : ∀ v : Place K (RatFunc K), v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have eq := Divisor.degree_eq_zero_of_isPrincipal (canonical_variation (dX_ne_zero K) hω)
  rw [map_sub, rational_coordinate_divisor K, Divisor.degree_single,
    deg_placeInfty K, Nat.cast_one, mul_one] at eq
  exact sub_eq_zero.mp eq

theorem genus_ratFunc_eq_zero_of_perfectField
    [HasCanonicalDivisor (K := K) (F := RatFunc K)] : genus K (RatFunc K) = 0 := by
  classical
  have witness : ∃ ω : Ω[RatFunc K⁄K], ω ≠ 0 := ⟨_, dX_ne_zero K⟩
  rw [genus, dite_eq_left witness, canonicalInvariants, rational_canonical_degree K]
  rfl

end AlgebraicCurve

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Genus_ratFunc_eq_zero_of_perfectField

theorem solution_inst (K : Type*) [Field K] [PerfectField K] [IsCurveOver K (RatFunc K)] :
    HasCanonicalDivisor (K := K) (F := RatFunc K) := by
  exact instHasCanonicalDivisorRatFuncPerfectField K

theorem solution_degree (K : Type*) [Field K] [PerfectField K] [IsCurveOver K (RatFunc K)]
    [HasCanonicalDivisor (K := K) (F := RatFunc K)] {ω : Ω[RatFunc K⁄K]} (hω : ω ≠ 0) :
    Divisor.degree (canonicalDivisorOf hω) = -2 :=
  rational_canonical_degree K hω

end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Genus_ratFunc_eq_zero_of_perfectField
