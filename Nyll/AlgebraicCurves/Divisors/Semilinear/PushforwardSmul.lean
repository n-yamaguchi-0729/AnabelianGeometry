/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Semilinear.RestrictSmul
public import Nyll.AlgebraicCurves.Divisors.Semilinear.InertiaDegSmul

/-! # Equivariance of divisor pushforward -/

public section

namespace AlgebraicCurve.SemilinearAut

theorem pushforward_smul {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F']
    {g : SemilinearAut K F} {g' : SemilinearAut K F'}
    (hgg' : IntertwinesAlong (algebraMap F F') g g') (D : Divisor K F') :
    Divisor.pushforward F (g' • D) = g • Divisor.pushforward F D := by
  let push := Divisor.pushforward (K := K) (F' := F') F
  let e := (DistribMulAction.toAddEquiv (Divisor K F) g).toAddMonoidHom
  let e' := (DistribMulAction.toAddEquiv (Divisor K F') g').toAddMonoidHom
  have heq : push.comp e' = e.comp push := by
    apply Finsupp.addHom_ext
    intro w n
    change Divisor.pushforward F (g' • Finsupp.single w n) =
      g • Divisor.pushforward F (Finsupp.single w n)
    simp only [smul_single, Divisor.pushforward_single,
      restrict_smul hgg' w, inertiaDeg_smul hgg' w]
  exact DFunLike.congr_fun heq D

end AlgebraicCurve.SemilinearAut

namespace AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_pushforward_smul

/-- Compatibility name for the exported semilinear action theorem. -/
alias solution := AlgebraicCurve.SemilinearAut.pushforward_smul

end AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_pushforward_smul
