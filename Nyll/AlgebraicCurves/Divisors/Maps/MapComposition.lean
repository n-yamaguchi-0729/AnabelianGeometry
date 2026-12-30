/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition
public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexComp
public import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegAlongComp
public import Nyll.AlgebraicCurves.Geometry.FundamentalIdentityAlong
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteAlongSurjective

import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.FinrankAlongComp
import Nyll.AlgebraicCurves.Divisors.Norm.PushforwardPullbackFinite

/-! # Composing weighted divisor maps along field homomorphisms -/

@[expose] public section

namespace AlgebraicCurve.Divisor

theorem pullbackAlong_pullbackAlong {K F F' F'' : Type*} [Field K]
  [Field F] [Field F'] [Field F''] [Algebra K F] [Algebra K F'] [Algebra K F''] (φ : F →ₐ[K] F') (χ
  : F' →ₐ[K] F'') [HasPrincipalDivisors K F'] [HasPrincipalDivisors K F''] (hφ :
  φ.toRingHom.IsIntegral) (hχ : χ.toRingHom.IsIntegral) (hχφ : (χ.comp φ).toRingHom.IsIntegral) (D
  : Divisor K F) : Divisor.pullbackAlong χ hχ (Divisor.pullbackAlong φ hφ D) =
  Divisor.pullbackAlong (χ.comp φ) hχφ D := by
  apply Finsupp.ext
  intro w
  simp only [pullbackAlong_apply, Place.restrictAlong_restrictAlong φ χ hφ hχ hχφ,
    Place.ramificationIndexAlong_comp φ χ hφ hχ hχφ, Nat.cast_mul, mul_assoc]

theorem pushforwardAlong_comp
    {K F F' F'' : Type*} [Field K] [Field F] [Field F'] [Field F'']
    [Algebra K F] [Algebra K F'] [Algebra K F'']
    (φ : F →ₐ[K] F') (ψ : F' →ₐ[K] F'')
    (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral) (hψφ : (ψ.comp
      φ).toRingHom.IsIntegral)
    (D : Divisor K F'') :
    Divisor.pushforwardAlong (ψ.comp φ) hψφ D =
      Divisor.pushforwardAlong φ hφ (Divisor.pushforwardAlong ψ hψ D) := by
  rw [← Finsupp.sum_single D, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [pushforwardAlong_single, pushforwardAlong_single, pushforwardAlong_single,
    Place.restrictAlong_restrictAlong φ ψ hφ hψ hψφ, Place.inertiaDegAlong_comp φ ψ hφ hψ hψφ,
    Nat.cast_mul, mul_assoc]

theorem pushforwardAlong_pushforwardAlong {K F F' F'' : Type*} [Field
  K] [Field F] [Field F'] [Field F''] [Algebra K F] [Algebra K F'] [Algebra K F''] (φ : F →ₐ[K] F')
  (χ : F' →ₐ[K] F'') (hφ : φ.toRingHom.IsIntegral) (hχ : χ.toRingHom.IsIntegral) (hχφ : (χ.comp
  φ).toRingHom.IsIntegral) (D : Divisor K F'') : Divisor.pushforwardAlong φ hφ
  (Divisor.pushforwardAlong χ hχ D) = Divisor.pushforwardAlong (χ.comp φ) hχφ D :=
  (pushforwardAlong_comp φ χ hφ hχ hχφ D).symm

/-- A finite separable field map acts by its degree when pullback is followed by pushforward. -/
theorem pushforwardAlong_pullbackAlong_of_finite_separable {K F F' : Type*}
    [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [HasPrincipalDivisors K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (finite : FiniteAlong K φ)
    (sep : SeparableAlong K φ) (D : Divisor K F) :
    pushforwardAlong φ hφ (pullbackAlong φ hφ D) = (finrankAlong K φ : ℤ) • D := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  have : Module.Finite F F' := finite
  have : SumRamificationInertia K F F' :=
    sumRamificationInertiaAlong φ hφ finite sep
  exact pushforward_pullback_of_finite (F' := F') D

theorem pushforwardAlong_pullbackAlong_of_surjective {K F F' : Type*}
  [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [HasPrincipalDivisors K F'] (φ : F
  →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hs : Function.Surjective φ) (D : AlgebraicCurve.Divisor
  K F) : AlgebraicCurve.Divisor.pushforwardAlong φ hφ (AlgebraicCurve.Divisor.pullbackAlong φ hφ D)
  = D := by
  let : Algebra F F' := algebraAlong φ
  have rank := finrankAlong_of_surjective φ hs
  have sep : SeparableAlong K φ := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hs y
    exact isSeparable_algebraMap (K := F') x
  rw [pushforwardAlong_pullbackAlong_of_finite_separable φ hφ
    (finiteAlong_of_surjective φ hs) sep, rank, Nat.cast_one, one_smul]

end AlgebraicCurve.Divisor
