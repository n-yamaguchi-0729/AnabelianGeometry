/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremPerfectField
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremResidueTheoremK
public import Nyll.AlgebraicCurves.Divisors.Principal.InstHasCanonicalDivisorRatFuncPerfectField

/-! # Transport the perfect-field residue theorem to any normalized local choices -/

@[expose] public section

namespace AlgebraicCurve

theorem residueTheorem_of_isAlgClosed
    {K F : Type*} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F]
    [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)]
    [∀ w : AlgebraicCurve.Place K F, w.DCoordGenerates]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra.IsIntegral (RatFunc K) F] [Module.Finite (RatFunc K) F]
    [AlgebraicCurve.HasLocalResidue K F]
    [∀ w : AlgebraicCurve.Place K F, w.FiniteResidue]
    [Nontrivial Ω[F⁄K]]
    (hcurve : AlgebraicCurve.IsCurveOver K F)
    [AlgebraicCurve.IsCurveOver K (RatFunc K)]
    [∀ u : AlgebraicCurve.Place K (RatFunc K), u.FiniteResidue]
    [AlgebraicCurve.HasCanonicalLocalResidueKStar K F]
    [Algebra.IsSeparable (RatFunc K) F]
    [Nontrivial Ω[(RatFunc K)⁄K]] [∀ v : AlgebraicCurve.Place K (RatFunc K), v.DCoordGenerates] :
    ∀ [AlgebraicCurve.HasPrincipalDivisors K F], AlgebraicCurve.ResidueTheorem K F := by
  have : HasCanonicalDivisor (K := K) (F := RatFunc K) :=
    instHasCanonicalDivisorRatFuncPerfectField K
  let chosen := fun v : Place K F => HasCanonicalLocalResidueKStar.dataKStar v
  let standard : HasCanonicalLocalResidueKStar K F := instHasCanonicalLocalResidueKStar
  intro _ ω hω f
  change weilOfKaehlerK chosen hω ⟨diagonalHom K F f, diagonal_mem_adeleSpace f⟩ = 0
  rw [weilOfKaehlerK_independent chosen standard.dataKStar hω]
  exact residueTheorem_of_perfectField (K := K) (F := F) hω f

end AlgebraicCurve
