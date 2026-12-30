/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg

/-!
# Place sum ramification Index Along mul inertia Deg Along
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_sum_ramificationIndexAlong_mul_inertiaDegAlong

open AlgebraicCurve AlgebraicCurve.SemilinearAut
open scoped Pointwise

noncomputable section

theorem _root_.AlgebraicCurve.Place.sum_ramificationIndexAlong_mul_inertiaDegAlong {K F F' : Type*}
  [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →ₐ[K] F') (hφ :
  φ.toRingHom.IsIntegral) [HasPrincipalDivisors K F'] (hfin : FiniteAlong K φ) (hsep :
  SeparableAlong K φ) (v : Place K F) : ∑ w ∈ Place.fiberAlong φ hφ v, (w.ramificationIndexAlong φ
  : ℤ) * (w.inertiaDegAlong φ hφ : ℤ) = (finrankAlong K φ : ℤ) := by
  exact @Place.sum_ramificationIndex_mul_inertiaDeg K F F' _ _ _ _ _
    (algebraAlong φ) (isScalarTower_along φ) hfin hsep inferInstance v

end
end AlgebraicCurves.Places.Proofs.Place_sum_ramificationIndexAlong_mul_inertiaDegAlong
end ProofImplementation
