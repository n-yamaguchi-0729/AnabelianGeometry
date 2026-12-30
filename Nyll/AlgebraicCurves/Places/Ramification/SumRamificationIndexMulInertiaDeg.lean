/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter
public import Nyll.AlgebraicCurves.Places.Ramification.FiberCenterResidueComparison
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Orders.MinpolyCoefficientOrder

/-! # The ramification and inertia degree sum for a finite separable field extension -/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_sum_ramificationIndex_mul_inertiaDeg

open _root_.AlgebraicCurve _root_.AlgebraicCurve.Place IsDedekindDomain

noncomputable section

theorem _root_.AlgebraicCurve.Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (v : Place K F) :
    ∑ w ∈ v.fiberOver F', (w.ramificationIndex F : ℤ) * (w.inertiaDeg F : ℤ) =
      (Module.finrank F F' : ℤ) := by
  classical
  let A := v.toValuationSubring
  let B := integralClosureAt F' v
  let p := IsLocalRing.maximalIdeal A
  let e := v.fiberOverEquivPrimesOver (F' := F')
  have hterm (w : v.fiberOver F') :
      w.val.ramificationIndex F * w.val.inertiaDeg F =
        (e w).val.ramificationIdx A * (e w).val.inertiaDeg A := by
    have hw := (mem_fiberOver v).mp w.property
    let Q := fiberCenter F' v hw
    change w.val.ramificationIndex F * w.val.inertiaDeg F =
      Q.asIdeal.ramificationIdx A * Q.asIdeal.inertiaDeg A
    rw [Place.ramificationIndex_eq_ramificationIdx_fiberCenter v hw,
      _root_.AlgebraicCurve.Place.inertiaDeg_eq_inertiaDeg_fiberCenter v hw]
  have hsum : ∑ w ∈ v.fiberOver F', w.ramificationIndex F * w.inertiaDeg F = Module.finrank F F' :=
    calc
      ∑ w ∈ v.fiberOver F', w.ramificationIndex F * w.inertiaDeg F
          = ∑ w : v.fiberOver F', w.val.ramificationIndex F * w.val.inertiaDeg F := by
            rw [← Finset.sum_attach (v.fiberOver F')
              (fun w => w.ramificationIndex F * w.inertiaDeg F), ← Finset.univ_eq_attach]
      _ = ∑ Q : p.primesOver B, Q.val.ramificationIdx A * Q.val.inertiaDeg A :=
        Fintype.sum_equiv e _ _ hterm
      _ = Module.finrank A B := Ideal.sum_ramification_inertia_eq_finrank p B
      _ = Module.finrank F F' := (IsFractionRing.finrank_eq A F B F').symm
  exact_mod_cast hsum

theorem _root_.AlgebraicCurve.Place.sum_ramificationIndex_mul_inertiaDeg
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    [HasPrincipalDivisors K F'] (v : Place K F) :
    ∑ w ∈ v.fiber F', (w.ramificationIndex F : ℤ) * (w.inertiaDeg F : ℤ) =
      (Module.finrank F F' : ℤ) := by
  rw [Place.fiber_eq_fiberOver]
  exact v.sum_ramificationIndex_mul_inertiaDeg_fiberOver

theorem _root_.AlgebraicCurve.Place.sum_ramificationIndex_mul_inertiaDeg_le_finrank
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (v : Place K F) (S : Finset (Place K F')) (hS : ∀ w ∈ S, w.restrict F = v) :
    ∑ w ∈ S, (w.ramificationIndex F : ℤ) * (w.inertiaDeg F : ℤ) ≤ (Module.finrank F F' : ℤ) := by
  rw [← v.sum_ramificationIndex_mul_inertiaDeg_fiberOver (F' := F')]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => (mem_fiberOver v).mpr (hS w hw))
    fun w _ _ => ?_
  exact mul_nonneg (Int.natCast_nonneg (w.ramificationIndex F))
    (Int.natCast_nonneg (w.inertiaDeg F))

namespace AlgebraicCurve

scoped instance instSumRamificationInertia {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [HasPrincipalDivisors K F'] :
    SumRamificationInertia K F F' :=
  ⟨fun v => v.sum_ramificationIndex_mul_inertiaDeg⟩

end AlgebraicCurve

end

end AlgebraicCurves.Places.Proofs.Place_sum_ramificationIndex_mul_inertiaDeg
end ProofImplementation
