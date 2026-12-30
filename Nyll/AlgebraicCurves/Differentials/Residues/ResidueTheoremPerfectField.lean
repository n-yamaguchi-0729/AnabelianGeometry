/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremRatFuncPerfectField
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremResidueTheoremRatFunc
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTraceCompletionCommute

/-! # The residue theorem for separable covers over a perfect field -/

public section

namespace AlgebraicCurve

/-- Over a perfect field any finite separable extension of a curve field
inherits the global residue theorem. -/
theorem residueTheorem_of_finite_separable
    {K E F : Type*} [Field K] [PerfectField K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
    [Module.Finite E F] [Algebra.IsSeparable E F]
    [IsCurveOver K E] [IsCurveOver K F]
    [HasCanonicalDivisor (K := K) (F := E)] [HasCanonicalDivisor (K := K) (F := F)]
    [∀ v : Place K E, v.DCoordGenerates] [∀ w : Place K F, w.DCoordGenerates]
    (base : ResidueTheorem K E) : ResidueTheorem K F := by
  have : Algebra.IsIntegral E F := Algebra.IsIntegral.of_finite E F
  intro ω hω x
  exact residueTheorem_of_completion_trace base
    (residueTraceCompletionCommute (K := K) (E := E) (F := F)) hω x

theorem residueTheorem_of_perfectField
    {K F : Type*} [Field K] [PerfectField K]
    [Field F] [Algebra K F]
    [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)]
    [∀ w : AlgebraicCurve.Place K F, w.DCoordGenerates]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra.IsIntegral (RatFunc K) F] [Module.Finite (RatFunc K) F]
    [∀ w : AlgebraicCurve.Place K F, w.FiniteResidue]
    [Nontrivial Ω[F⁄K]]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K (RatFunc K)]
    [∀ u : AlgebraicCurve.Place K (RatFunc K), u.FiniteResidue]
    [Algebra.IsSeparable (RatFunc K) F]
    [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := RatFunc K)]
    [Nontrivial Ω[(RatFunc K)⁄K]] [∀ v : AlgebraicCurve.Place K (RatFunc K), v.DCoordGenerates] :
    AlgebraicCurve.ResidueTheorem K F :=
  residueTheorem_of_finite_separable (F := F) (residueTheorem_ratFunc_of_perfectField K)

end AlgebraicCurve
