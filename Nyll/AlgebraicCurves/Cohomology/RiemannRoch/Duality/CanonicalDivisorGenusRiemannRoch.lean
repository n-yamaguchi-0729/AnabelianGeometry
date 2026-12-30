/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.FunctionFieldRiemannRochAlgClosedCurve
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
public import Nyll.AlgebraicCurves.FunctionFields.Rational.RatFuncCoordinateFromAdjoin
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.FunctionFieldRiemannRochAlgClosedTranscendental
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusEqGenusFF
public import Nyll.AlgebraicCurves.Cohomology.WeilDualityAdelicFunctionFieldRiemannRoch

/-! # Canonical and adelic genus in Riemann–Roch -/

public section

namespace AlgebraicCurve


theorem genus_eq_genusFF_of_essFiniteType {K F : Type*}
    [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] [HasCanonicalDivisor (K := K) (F := F)] :
    genus K F = genusFF K F := by
  obtain ⟨_, _, _, _⟩ := IsCurveOver.exists_separating_ratFunc_algebra (K := K) (F := F)
  have : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have constants := constantsAreBase_of_isAlgClosed K F
  have dual : WeilDualityAdelic K F :=
    weilDualityAdelic_of_functionFieldRiemannRoch_of_stichtenothGenusExists
    riemannRoch_of_essFiniteType (RationalFunctionField.stichtenothGenusExists K F constants)
  exact genus_eq_genusFF riemannRoch_of_essFiniteType dual constants

theorem exists_canonicalDivisor_genusFF_riemannRoch (K F : Type*)
    [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] :
    ∃ C : Divisor K F, ∀ D : Divisor K F,
      (ell D : ℤ) - ell (C - D) = Divisor.degree D + 1 - genusFF K F := by
  have : HasCanonicalDivisor (K := K) (F := F) := hasCanonicalDivisor_of_isCurveOver
  have : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  obtain ⟨ω, nonzero⟩ := exists_ne (0 : KaehlerDifferential K F)
  refine ⟨canonicalDivisorOf nonzero, fun D => ?_⟩
  rw [← genus_eq_genusFF_of_essFiniteType]
  exact riemannRoch_of_essFiniteType (K := K) (F := F) nonzero D

theorem exists_canonicalDivisor_genus_riemannRoch (K : Type*) [Field K]
    [IsAlgClosed K] (F : Type*) [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] :
    ∃ (Kc : Divisor K F) (g : ℕ), ∀ D : Divisor K F,
      (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g := by
  obtain ⟨C, formula⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  exact ⟨C, genusFF K F, formula⟩

end AlgebraicCurve
