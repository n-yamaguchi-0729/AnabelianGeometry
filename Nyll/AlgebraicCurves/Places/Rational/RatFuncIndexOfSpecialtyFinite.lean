/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncStichtenothGenusExistsRatFuncTower

/-! A finite rational-function tower has a finite adelic quotient. -/

@[expose] public section

open AlgebraicCurve

open AlgebraicCurves.Places.Rational.Proofs.RationalFieldStichtenothRatFunc.AlgebraicCurve
  (riemannGenusBounded_of_poleDivisorPackage)
open AlgebraicCurves.Places.Rational.Proofs
open RationalFieldStichtenothRatFunc.AlgebraicCurve.RationalFunctionField
  (hasPoleDivisorPackage_of_ratFunc_tower)

theorem AlgebraicCurve.RationalFunctionField.indexOfSpecialtyFinite_of_ratFunc_tower
    (K : Type*) [Field K] (F : Type*) [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] [Algebra.IsSeparable (RatFunc K) F]
    [IsCurveOver K F] [Nonempty (Place K F)]
    [FiniteDimensional K (LSpace (0 : Divisor K F))] :
    IndexOfSpecialtyFinite K F := by
  classical
  have : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  let P : PoleDivisorPackage K F :=
    (hasPoleDivisorPackage_of_ratFunc_tower (K := K) (F := F)).some
  have hbounded : RiemannGenusBounded K F :=
    riemannGenusBounded_of_poleDivisorPackage P
  obtain ⟨γ, D, hD⟩ := exists_riemannGenusReachedAt_of_bounded hbounded
  exact ⟨D, (indexOfSpecialty_eq_of_genusReached hD D).1⟩
