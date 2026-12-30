/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch
public import Nyll.AlgebraicCurves.Differentials.Residues.Construction
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.FunctionFieldRiemannRochAlgClosed

/-! # A finite separable presentation supplies Riemann–Roch -/

public section

namespace AlgebraicCurve


theorem riemannRoch_of_separating_presentation {K F : Type*}
    [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] [Algebra.IsSeparable (RatFunc K) F]
    [IsCurveOver K (RatFunc K)] [∀ v : Place K (RatFunc K), v.DCoordGenerates] :
    FunctionFieldRiemannRoch K F := by
  intro curve _ _ ω hω D
  have : Algebra.IsIntegral (RatFunc K) F := Algebra.IsIntegral.of_finite _ _
  let : HasCanonicalLocalResidueKStar K F := instHasCanonicalLocalResidueKStar
  have : HasSeparableResidue K F := HasSeparableResidue.of_perfectField_of_isCurveOver
  exact functionFieldRiemannRoch_of_isAlgClosed (K := K) (F := F) hω D

theorem functionFieldRiemannRoch_of_isAlgClosed_of_isCurveOver
    {K F : Type*} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F]
    [HasCanonicalDivisor (K := K) (F := F)]
    [∀ w : Place K F, w.DCoordGenerates]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra.IsIntegral (RatFunc K) F]
    [∀ w : Place K F, w.FiniteResidue]
    [Nontrivial Ω[F⁄K]]
    [IsCurveOver K F] [IsCurveOver K (RatFunc K)]
    [∀ u : Place K (RatFunc K), u.FiniteResidue]
    [Algebra.IsSeparable (RatFunc K) F]
    [Nontrivial Ω[(RatFunc K)⁄K]] [∀ v : Place K (RatFunc K), v.DCoordGenerates]
    [FiniteDimensional (RatFunc K) F] : FunctionFieldRiemannRoch K F := by
  exact riemannRoch_of_separating_presentation

end AlgebraicCurve
