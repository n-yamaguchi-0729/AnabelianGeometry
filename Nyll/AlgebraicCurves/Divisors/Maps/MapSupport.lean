/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Supports of the weighted maps on divisors -/

@[expose] public section

namespace AlgebraicCurve.Divisor

/-- All ramification indices are positive, so each fibre occurs in full. -/
theorem support_pullback_eq_biUnion {K F F' : Type*} [Field K] [Field F]
  [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral
  F F'] [HasPrincipalDivisors K F'] [DecidableEq (Place K F')] (E : Divisor K F) :
  (Divisor.pullback F' E).support = E.support.biUnion (fun v => v.fiber F') := by
  ext w
  rw [Finsupp.mem_support_iff, pullback_apply, Finset.mem_biUnion]
  constructor
  · intro nonzero
    exact ⟨w.restrict F, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul nonzero),
      w.restrict_mem_fiber⟩
  · rintro ⟨v, hv, hw⟩
    rw [Place.mem_fiber.mp hw]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr (w.ramificationIndex_pos (F := F)).ne')
      (Finsupp.mem_support_iff.mp hv)

theorem support_pullback_subset {K F F' : Type*} [Field K] [Field F]
  [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral
  F F'] [HasPrincipalDivisors K F'] [DecidableEq (Place K F')] (E : Divisor K F) :
  (Divisor.pullback F' E).support ⊆ E.support.biUnion (fun v => v.fiber F') := by
  intro w hw
  rw [support_pullback_eq_biUnion] at hw
  exact hw

theorem support_pushforward_subset {K F F' : Type*} [Field K] [Field
  F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsIntegral F F'] [DecidableEq (Place K F)] (D : Divisor K F') : (Divisor.pushforward F
  D).support ⊆ D.support.image (fun w => w.restrict F) := by
  intro v hv
  rw [pushforward, collectPoints, Finsupp.liftAddHom_apply] at hv
  obtain ⟨w, hw, belongs⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hv)
  change v ∈ (Finsupp.single (w.restrict F) ((w.inertiaDeg F : ℤ) * D w)).support at belongs
  exact Finset.mem_image.mpr ⟨w, hw, (Finset.mem_singleton.mp
    (Finsupp.support_single_subset belongs)).symm⟩

end AlgebraicCurve.Divisor
