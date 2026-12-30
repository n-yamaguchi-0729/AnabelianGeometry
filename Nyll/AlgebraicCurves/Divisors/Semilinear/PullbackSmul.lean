/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Semilinear.RestrictSmul
public import Nyll.AlgebraicCurves.Divisors.Semilinear.RamificationIndexSmul

/-! # Equivariance of divisor pullback -/

@[expose] public section

namespace AlgebraicCurve.SemilinearAut

theorem pullback_smul {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F']
    {g : SemilinearAut K F} {g' : SemilinearAut K F'} [HasPrincipalDivisors K F']
    (hgg' : IntertwinesAlong (algebraMap F F') g g') (D : Divisor K F) :
    Divisor.pullback F' (g • D) = g' • Divisor.pullback F' D := by
  refine Finsupp.ext fun t => ?_
  obtain ⟨w, rfl⟩ := MulAction.surjective g' t
  simp only [Divisor.pullback_apply, restrict_smul hgg' w, ramificationIndex_smul hgg' w,
    divisor_smul_apply_smul]

end AlgebraicCurve.SemilinearAut

namespace AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_pullback_smul

/-- Compatibility name for the exported semilinear action theorem. -/
alias solution := AlgebraicCurve.SemilinearAut.pullback_smul

end AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_pullback_smul
