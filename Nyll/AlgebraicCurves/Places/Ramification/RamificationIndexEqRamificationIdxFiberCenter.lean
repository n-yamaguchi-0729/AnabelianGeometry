/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Ramification.LeOrdIffMemPowFiberCenter
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Basic

/-! # The ramification index at the centre of an extending place -/

@[expose] public section

namespace AlgebraicCurve.Place

open IsLocalRing UniqueFactorizationMonoid

theorem ramificationIndex_eq_ramificationIdx_fiberCenter {K F F' : Type*}
    [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (v : Place K F) {w : Place K F'} (hw : w.restrict F = v) :
    w.ramificationIndex F = (Place.fiberCenter F' v hw).asIdeal.ramificationIdx
      v.toValuationSubring := by
  let A := v.toValuationSubring
  let B := integralClosureAt F' v
  let P := fiberCenter F' v hw
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  let r : B := algebraMap A B π
  have hr : r ≠ 0 := algebraMap_integralClosureAt_ne_zero hπ.ne_zero
  have hmap : (maximalIdeal A).map (algebraMap A B) = Ideal.span {r} := by
    rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have hnonzero : (maximalIdeal A).map (algebraMap A B) ≠ ⊥ := by
    rw [hmap, ne_eq, Ideal.span_singleton_eq_bot]
    exact hr
  have : P.asIdeal.LiesOver (maximalIdeal A) := fiberCenter_liesOver hw
  have hidx := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    (maximalIdeal A) P.asIdeal hnonzero
  have hord : w.ord (algebraMap B F' r) = (w.ramificationIndex F : ℤ) := by
    rw [ord_algebraMap_integralClosureAt hw, ValuationSubring.algebraMap_apply,
      v.ord_coe_irreducible hπ, mul_one]
  have hcount := count_normalizedFactors_span_singleton hw hr
  rw [hord, Int.toNat_natCast] at hcount
  rw [hmap] at hidx
  exact hcount.symm.trans hidx.symm

end AlgebraicCurve.Place
