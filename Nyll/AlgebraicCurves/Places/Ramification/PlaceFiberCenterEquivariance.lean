/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.CenterOverDVR

import Nyll.AlgebraicCurves.Places.Ramification.FiberCenterResidueComparison
import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter
import Nyll.ValuedFieldTheory.Valuation.Subring.Ramification.SmulEqCardStabilizerEqRamificationIdxMulInertiaDeg

/-!
# Equivariance of the actual place–normalization-prime correspondence

The existing fiber center carries the actual field action to the prescribed
normalization action. Consequently the two literal stabilizer conditions agree.
The place center is the center of its valuation subring on the normalization.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace AlgebraicCurve.Place

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- Restriction of places identifies domination of the base valuation subring. -/
theorem over_of_restrict_eq [Algebra.IsIntegral F L] {v : Place k F} {w : Place k L}
    (hw : w.restrict F = v) : ValuationSubring.DVR.Over v.toValuationSubring w.toValuationSubring :=
  (ValuationSubring.DVR.over_iff_comap_eq _ _).mpr (by rw [← restrict_toValuationSubring, hw])

variable [FiniteDimensional F L] [Algebra.IsSeparable F L]

variable (v : Place k F)

local instance fiberNormalizationAction :
    MulSemiringAction Gal(L/F) (integralClosureAt L v) :=
  IsIntegralClosure.MulSemiringAction v.toValuationSubring F L (integralClosureAt L v)

omit [FiniteDimensional F L] in
/-- The center of the translated place is the translated normalization prime. -/
theorem fiberCenter_ofAlgAut_smul_asIdeal
    (w : Place k L) (hw : w.restrict F = v) (σ : Gal(L/F)) :
    (fiberCenter L v ((restrict_ofAlgAut_smul σ w).trans hw)).asIdeal =
      σ • (fiberCenter L v hw).asIdeal := by
  let V := w.toValuationSubring
  let wσ := SemilinearAut.ofAlgAut (σ.restrictScalars k) • w
  have hwσ : wσ.restrict F = v := (restrict_ofAlgAut_smul σ w).trans hw
  have hVσ : wσ.toValuationSubring = σ • V := rfl
  let hV := (over_of_restrict_eq hw).mem
  have hσ : ∀ c : v.toValuationSubring, algebraMap v.toValuationSubring L c ∈ σ • V :=
    hVσ ▸ (over_of_restrict_eq hwσ).mem
  have h := ValuationSubring.DVR.center_smul σ V hV hσ
  exact h

/-- Stabilizing the literal fiber-center ideal is equivalent to fixing its place. -/
theorem fiberCenter_stabilizer_iff
    (w : Place k L) (hw : w.restrict F = v) (σ : Gal(L/F)) :
    σ • (fiberCenter L v hw).asIdeal = (fiberCenter L v hw).asIdeal ↔
      SemilinearAut.ofAlgAut (σ.restrictScalars k) • w = w := by
  have heq := fiberCenter_ofAlgAut_smul_asIdeal v w hw σ
  constructor
  · intro h
    apply eq_of_fiberCenter_eq ((restrict_ofAlgAut_smul σ w).trans hw) hw
    apply HeightOneSpectrum.ext
    exact heq.trans h
  · intro h
    have hfiber :
        (⟨SemilinearAut.ofAlgAut (σ.restrictScalars k) • w,
          (restrict_ofAlgAut_smul σ w).trans hw⟩ :
          {z : Place k L // z.restrict F = v}) = ⟨w, hw⟩ := Subtype.ext h
    have hc := congrArg
      (fun z : {z : Place k L // z.restrict F = v} =>
        ((fiberEquiv L v) z).asIdeal) hfiber
    exact heq.symm.trans hc

/-- The prime-to-place correspondence identifies the two stabilizer conditions. -/
theorem placeOfPrime_stabilizer_iff
    (P : HeightOneSpectrum (integralClosureAt L v)) (σ : Gal(L/F)) :
    σ • P.asIdeal = P.asIdeal ↔
      SemilinearAut.ofAlgAut (σ.restrictScalars k) • placeOfPrime P =
        placeOfPrime P := by
  simpa only [fiberCenter_placeOfPrime] using
    fiberCenter_stabilizer_iff v (placeOfPrime P) (restrict_placeOfPrime P) σ

end AlgebraicCurve.Place

namespace AlgebraicCurve.Place

attribute [local instance] galoisPlaceAction

/-- In a finite Galois extension, the place stabilizer has order equal to the product of the
ramification index and the residue degree. -/
theorem card_galois_stabilizer
    {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] [IsGalois F L] (w : Place k L) :
    Nat.card {σ : L ≃ₐ[F] L // SemilinearAut.ofAlgAut (σ.restrictScalars k) • w = w} =
      w.ramificationIndex F * w.inertiaDeg F := by
  change Nat.card (MulAction.stabilizer (L ≃ₐ[F] L) w) = _
  let v := w.restrict F
  let P := fiberCenter L v (w := w) rfl
  let : P.asIdeal.IsPrime := P.isPrime
  let : P.asIdeal.LiesOver (IsLocalRing.maximalIdeal v.toValuationSubring) :=
    fiberCenter_liesOver (w := w) (v := v) rfl
  let : IsDedekindDomain (integralClosureAt L v) :=
    integralClosure.isDedekindDomain v.toValuationSubring F L
  let : Module.IsTorsionFree v.toValuationSubring (integralClosureAt L v) :=
    ValuationSubring.DVR.isTorsionFree_integralClosure F
  let : MulSemiringAction (L ≃ₐ[F] L) (integralClosureAt L v) :=
    IsIntegralClosure.MulSemiringAction v.toValuationSubring F L (integralClosureAt L v)
  have hstab : MulAction.stabilizer (L ≃ₐ[F] L) w =
      MulAction.stabilizer (L ≃ₐ[F] L) P.asIdeal := by
    ext σ
    exact (fiberCenter_stabilizer_iff v w rfl σ).symm
  rw [hstab, ValuationSubring.DVR.card_stabilizer_normalization F P.asIdeal,
    ← ramificationIndex_eq_ramificationIdx_fiberCenter v (w := w) rfl,
    ← inertiaDeg_eq_inertiaDeg_fiberCenter v (w := w) rfl]

/-- At a degree-one place the Galois stabilizer has order equal to the ramification index. -/
theorem card_galois_stabilizer_eq_ramificationIndex_of_deg_eq_one
    {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] [IsGalois F L] (w : Place k L) (hw : w.deg = 1) :
    Nat.card (MulAction.stabilizer Gal(L/F) w) = w.ramificationIndex F := by
  have h := card_galois_stabilizer (F := F) w
  rw [w.inertiaDeg_eq_one_of_deg_eq_one (F := F) hw, mul_one] at h
  exact h

end AlgebraicCurve.Place
