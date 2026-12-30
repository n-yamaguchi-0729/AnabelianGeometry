/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear

import Mathlib.NumberTheory.RamificationInertia.Galois
import Nyll.AlgebraicCurves.Places.Ramification.FiberCenterResidueComparison
import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter
import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegAlongComp
import Nyll.AlgebraicCurves.Places.Ramification.PlaceFiberCenterEquivariance
import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexComp

/-! # Ramification and inertia indices on a Galois fibre of places -/

@[expose] public section

namespace AlgebraicCurve.Place

open scoped Pointwise

variable {K F' M : Type*} [Field K] [Field F'] [Field M] [Algebra K F'] [Algebra K M]
  [Algebra F' M] [IsScalarTower K F' M]

private theorem indices_eq_of_restrict_eq [FiniteDimensional F' M] [IsGalois F' M]
    (W W' : Place K M) (h : W'.restrict F' = W.restrict F') :
    W'.ramificationIndex F' = W.ramificationIndex F' ∧ W'.inertiaDeg F' = W.inertiaDeg F' := by
  let v := W.restrict F'
  let A := v.toValuationSubring
  let B := integralClosureAt M v
  let p := IsLocalRing.maximalIdeal A
  let P := fiberCenter M v (w := W') h
  let Q := fiberCenter M v (w := W) rfl
  let : P.asIdeal.IsPrime := P.isPrime
  let : Q.asIdeal.IsPrime := Q.isPrime
  let : P.asIdeal.LiesOver p := fiberCenter_liesOver h
  let : Q.asIdeal.LiesOver p := fiberCenter_liesOver (w := W) rfl
  let : MulSemiringAction Gal(M/F') B := IsIntegralClosure.MulSemiringAction A F' M B
  let : IsGaloisGroup Gal(M/F') A B := IsGaloisGroup.of_isFractionRing Gal(M/F') A B F' M
  constructor
  · rw [ramificationIndex_eq_ramificationIdx_fiberCenter v h,
      ramificationIndex_eq_ramificationIdx_fiberCenter v (w := W) rfl]
    exact Ideal.ramificationIdx_eq_of_isGaloisGroup p P.asIdeal Q.asIdeal Gal(M/F')
  · rw [inertiaDeg_eq_inertiaDeg_fiberCenter v h,
      inertiaDeg_eq_inertiaDeg_fiberCenter v (w := W) rfl]
    exact Ideal.inertiaDeg_eq_of_isGaloisGroup p P.asIdeal Q.asIdeal Gal(M/F')

theorem ramificationIndex_eq_of_restrict_eq [FiniteDimensional F' M] [IsGalois F' M]
    (W W' : Place K M) (h : W'.restrict F' = W.restrict F') :
    W'.ramificationIndex F' = W.ramificationIndex F' :=
  (indices_eq_of_restrict_eq W W' h).1

theorem inertiaDeg_eq_of_restrict_eq [FiniteDimensional F' M] [IsGalois F' M]
    (W W' : Place K M) (h : W'.restrict F' = W.restrict F') :
    W'.inertiaDeg F' = W.inertiaDeg F' :=
  (indices_eq_of_restrict_eq W W' h).2

/-- The ratio of place stabilizer orders in a Galois tower is the product of the ramification
index and inertia degree at the intermediate place. -/
theorem ramificationIndex_mul_inertiaDeg_mul_natCard_stabilizer_eq_natCard_stabilizer
    {k F F' M : Type*} [Field k] [Field F] [Field F'] [Field M]
    [Algebra k F] [Algebra k F'] [Algebra k M] [Algebra F F'] [Algebra F M] [Algebra F' M]
    [IsScalarTower k F F'] [IsScalarTower k F M] [IsScalarTower k F' M] [IsScalarTower F F' M]
    [FiniteDimensional F F'] [FiniteDimensional F' M] [FiniteDimensional F M] [IsGalois F M]
    (c : Place k M) :
    (c.restrict F').ramificationIndex F * (c.restrict F').inertiaDeg F *
        Nat.card {σ : M ≃ₐ[F'] M // SemilinearAut.ofAlgAut (σ.restrictScalars k) • c = c} =
      Nat.card {σ : M ≃ₐ[F] M // SemilinearAut.ofAlgAut (σ.restrictScalars k) • c = c} := by
  have : IsGalois F' M := IsGalois.tower_top_of_isGalois F F' M
  rw [card_galois_stabilizer (F := F') c, card_galois_stabilizer (F := F) c,
    ramificationIndex_eq_mul_ramificationIndex_restrict (F := F) (E := F') c,
    inertiaDeg_eq_mul_inertiaDeg_restrict (F := F) (E := F') c]
  ac_rfl

end AlgebraicCurve.Place
