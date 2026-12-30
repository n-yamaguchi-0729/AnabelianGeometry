/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Mathlib.FieldTheory.Galois.Basic

import Nyll.AlgebraicCurves.Places.Ramification.GaloisRestrictionIndices
import Nyll.AlgebraicCurves.Places.Ramification.PlaceFiberCenterEquivariance
import Nyll.AlgebraicCurves.Places.Restriction.AlgEquivSmulEqRestrictEq
import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition

/-!
# Compositions of divisor pushforward and pullback
-/

public section

namespace AlgebraicCurve.Divisor

/-- A pushforward coefficient is a sum over the full fibre. Extending the sum
to points outside the support contributes only zeros. -/
theorem pushforward_apply_fiber {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsIntegral F F'] [HasPrincipalDivisors K F']
    (D : Divisor K F') (v : Place K F) :
    pushforward F D v = ∑ w ∈ v.fiber F', D w * (w.inertiaDeg F : ℤ) := by
  classical
  rw [pushforward_apply, ← Finset.sum_filter]
  refine Finset.sum_subset (fun _ h => Place.mem_fiber.mpr (Finset.mem_filter.mp h).2) ?_
  intro w hw missing
  have off : w ∉ D.support :=
    fun h => missing (Finset.mem_filter.mpr ⟨h, Place.mem_fiber.mp hw⟩)
  rw [Finsupp.notMem_support_iff.mp off, zero_mul]

theorem pushforward_pullback_of_finite {K F F' : Type*} [Field K]
  [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsIntegral F F'] [HasPrincipalDivisors K F'] [Module.Finite F F']
  [SumRamificationInertia K F F'] (D : Divisor K F) : Divisor.pushforward F (Divisor.pullback F' D)
  = (Module.finrank F F' : ℤ) • D := by
  ext v
  rw [pushforward_apply_fiber, _root_.smul_apply, smul_eq_mul,
    ← SumRamificationInertia.sum_ramificationIndex_mul_inertiaDeg (F' := F') v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [pullback_apply, Place.mem_fiber.mp hw, mul_right_comm]

open scoped Pointwise

section Galois

attribute [local instance] Place.galoisPlaceAction

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
  [IsScalarTower K F F'] [FiniteDimensional F F'] [IsGalois F F']

private theorem card_galois_translates (w w' : Place K F') (h : w'.restrict F = w.restrict F) :
    Nat.card {σ : F' ≃ₐ[F] F' // σ • w = w'} = w.ramificationIndex F * w.inertiaDeg F := by
  obtain ⟨τ, hτ⟩ := Place.exists_algEquiv_smul_eq_of_restrict_eq w w' h
  change τ • w = w' at hτ
  have hmem (σ : F' ≃ₐ[F] F') :
      σ ∈ MulAction.stabilizer (F' ≃ₐ[F] F') w ↔ (Equiv.mulLeft τ) σ • w = w' := by
    change σ ∈ MulAction.stabilizer (F' ≃ₐ[F] F') w ↔ (τ * σ) • w = w'
    rw [mul_smul, ← hτ, smul_left_cancel_iff, MulAction.mem_stabilizer_iff]
  let e : MulAction.stabilizer (F' ≃ₐ[F] F') w ≃ {σ : F' ≃ₐ[F] F' // σ • w = w'} :=
    Equiv.subtypeEquiv (Equiv.mulLeft τ) hmem
  exact (Nat.card_congr e).symm.trans (Place.card_galois_stabilizer (F := F) w)

/-- Pulling back the pushforward of a divisor sums its Galois translates. -/
theorem sum_galois_smul_eq_pullback_pushforward
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] [FiniteDimensional F F'] [IsGalois F F']
    [AlgebraicCurve.HasPrincipalDivisors K F'] (D : AlgebraicCurve.Divisor K F') :
    ∑ σ : F' ≃ₐ[F] F', AlgebraicCurve.SemilinearAut.ofAlgAut (σ.restrictScalars K) • D
      = AlgebraicCurve.Divisor.pullback F' (AlgebraicCurve.Divisor.pushforward F D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [smul_zero, Finset.sum_const_zero, map_zero]
  | add D E hD hE =>
      rw [map_add, map_add, ← hD, ← hE, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => smul_add _ _ _
  | single w n =>
      rw [pushforward_single, pullback_single, Place.fiber_eq_fiberOver]
      simp only [SemilinearAut.smul_single]
      change (∑ σ : F' ≃ₐ[F] F', Finsupp.single (σ • w) n) = _
      have hmaps : ∀ σ ∈ (Finset.univ : Finset (F' ≃ₐ[F] F')),
          σ • w ∈ (w.restrict F).fiberOver F' := by
        intro σ _
        exact (Place.mem_fiberOver _).mpr (Place.restrict_ofAlgAut_smul σ w)
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : F' ≃ₐ[F] F' => σ • w) hmaps]
      refine Finset.sum_congr rfl fun w' hw' => ?_
      have h := (Place.mem_fiberOver _).mp hw'
      let fiber := (Finset.univ : Finset (F' ≃ₐ[F] F')).filter fun σ => σ • w = w'
      have hcard : fiber.card = w.ramificationIndex F * w.inertiaDeg F := by
        dsimp only [fiber]
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact card_galois_translates w w' h
      change (∑ σ ∈ fiber, Finsupp.single (σ • w) n) = _
      have hsingle (σ : F' ≃ₐ[F] F') (hσ : σ ∈ fiber) :
          Finsupp.single (σ • w) n = (Finsupp.single w' n : Divisor K F') :=
        congrArg (fun z => Finsupp.single z n) (Finset.mem_filter.mp hσ).2
      rw [Finset.sum_congr rfl hsingle, Finset.sum_const, hcard, Finsupp.smul_single, nsmul_eq_mul,
        Place.ramificationIndex_eq_of_restrict_eq w w' h]
      congr 1
      simp only [Nat.cast_mul]
      ac_rfl

end Galois

end AlgebraicCurve.Divisor
