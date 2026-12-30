/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDegAlong

/-! # Local multiplicities for an embedding of function fields -/

public section

namespace AlgebraicCurve

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

theorem sumRamificationInertiaAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    [HasPrincipalDivisors K F'] (hfin : FiniteAlong K φ) (hsep : SeparableAlong K φ) :
    let : Algebra F F' := algebraAlong φ
    let : IsScalarTower K F F' := isScalarTower_along φ
    let : Algebra.IsIntegral F F' := isIntegral_along φ hφ
    SumRamificationInertia K F F' := by
  intro alg tower integral
  exact ⟨Place.sum_ramificationIndexAlong_mul_inertiaDegAlong φ hφ hfin hsep⟩

theorem fundamentalIdentityAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    [HasPrincipalDivisors K F'] (hfin : FiniteAlong K φ) (hsep : SeparableAlong K φ) :
    FundamentalIdentityAlong K φ hφ := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  have : SumRamificationInertia K F F' := sumRamificationInertiaAlong φ hφ hfin hsep
  exact (inferInstance : FundamentalIdentity K F F')

end AlgebraicCurve
