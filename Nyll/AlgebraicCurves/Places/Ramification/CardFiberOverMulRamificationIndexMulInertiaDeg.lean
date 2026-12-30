/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Mathlib.FieldTheory.Galois.Basic
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg

import Mathlib.NumberTheory.RamificationInertia.Galois
import Nyll.AlgebraicCurves.Places.Ramification.FiberCenterResidueComparison
import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter

/-! # The degree formula for a Galois fibre of places -/

@[expose] public section

namespace AlgebraicCurve.Place

theorem card_fiberOver_mul_ramificationIndex_mul_inertiaDeg {K F' M : Type*} [Field K] [Field
  F'] [Field M]
    [Algebra K F'] [Algebra K M] [Algebra F' M] [IsScalarTower K F' M]
    [FiniteDimensional F' M] [IsGalois F' M] (w : Place K F') (W : Place K M)
    (hW : W.restrict F' = w) :
    (w.fiberOver M).card * (W.ramificationIndex F' * W.inertiaDeg F') = Module.finrank F' M := by
  let A := w.toValuationSubring
  let B := integralClosureAt M w
  let p := IsLocalRing.maximalIdeal A
  let P := fiberCenter M w hW
  let : P.asIdeal.IsPrime := P.isPrime
  let : P.asIdeal.LiesOver p := fiberCenter_liesOver hW
  let : MulSemiringAction Gal(M/F') B := IsIntegralClosure.MulSemiringAction A F' M B
  let : IsGaloisGroup Gal(M/F') A B := IsGaloisGroup.of_isFractionRing Gal(M/F') A B F' M
  have hcard := Nat.card_congr (w.fiberOverEquivPrimesOver (F' := M))
  rw [Nat.card_eq_finsetCard, Nat.card_coe_set_eq] at hcard
  have hdegree := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B Gal(M/F')
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P.asIdeal Gal(M/F'),
    Ideal.inertiaDegIn_eq_inertiaDeg p P.asIdeal Gal(M/F'),
    IsGalois.card_aut_eq_finrank] at hdegree
  rw [hcard, ramificationIndex_eq_ramificationIdx_fiberCenter w hW,
    inertiaDeg_eq_inertiaDeg_fiberCenter w hW]
  exact hdegree

end AlgebraicCurve.Place
