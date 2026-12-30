/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.IsGaloisGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-!
# Galois actions on the normalization of the affine line

Given a finite Galois extension of the fraction field of `K[X]`, its
Galois group acts on the integral closure, commutes with the constants
and has fixed ring `K[X]`. The additional scalar structures are scoped
to the normalization construction.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Normalization

open Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K[X] E]

/-- Constants act on the normalization through the polynomial ring. -/
noncomputable scoped instance algebra : Algebra K (integralClosure K[X] E) :=
  Algebra.compHom _ (algebraMap K K[X])

/-- The constants and polynomial actions form the natural tower. -/
scoped instance scalarTower : IsScalarTower K K[X] (integralClosure K[X] E) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- Equivariance over the polynomial ring implies equivariance over
the constants on the normalization. -/
scoped instance smulCommClass {G : Type*} [Group G] [MulSemiringAction G E]
    [SMulCommClass G K[X] E] : SMulCommClass G K (integralClosure K[X] E) where
  smul_comm g k b := by
    change g • (algebraMap K K[X] k • b) = algebraMap K K[X] k • (g • b)
    exact smul_comm g _ b

variable (K) (L : Type*) [Field L] [Algebra K[X] L] [IsFractionRing K[X] L]
  (E) [Algebra L E] [IsScalarTower K[X] L E]

include L

/-- The normalization contains the polynomial ring faithfully. -/
theorem algebraMap_injective : Function.Injective (algebraMap K[X] (integralClosure K[X] E)) := by
  have hi : Function.Injective (algebraMap K[X] E) := by
    rw [IsScalarTower.algebraMap_eq K[X] L E]
    exact (algebraMap L E).injective.comp (IsFractionRing.injective K[X] L)
  rw [IsScalarTower.algebraMap_eq K[X] (integralClosure K[X] E) E, RingHom.coe_comp] at hi
  exact Function.Injective.of_comp hi

variable [FiniteDimensional L E] [IsGalois L E]

/-- The normalization is a finite module over the polynomial ring. -/
theorem moduleFinite : Module.Finite K[X] (integralClosure K[X] E) :=
  IsIntegralClosure.finite K[X] L E _

/-- The integral closure is Noetherian for an arbitrary presentation
of the rational function field. -/
theorem isNoetherianRing : IsNoetherianRing (integralClosure K[X] E) :=
  IsIntegralClosure.isNoetherianRing K[X] L E _

/-- The Galois group of the function field extension acts faithfully
on the normalization with exactly the polynomial ring as invariants. -/
scoped instance isGaloisGroup : IsGaloisGroup Gal(E/L) K[X] (integralClosure K[X] E) := by
  have : IsFractionRing (integralClosure K[X] E) E :=
    integralClosure.isFractionRing_of_finite_extension L E
  exact IsGaloisGroup.of_isFractionRing _ _ _ L E

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Normalization
