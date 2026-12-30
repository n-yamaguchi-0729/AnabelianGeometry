/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSimpleBounds

/-! # Summing the weighted leading coefficients of simple poles -/

@[expose] public section

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  {s t : Finset (Place K F)} {P : Place K F} {D : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

theorem simpleBound_mono (h : t ⊆ s) : simpleBound t ≤ simpleBound s :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Finsupp.single_nonneg.mpr zero_le_one

theorem simpleBound_le_sub (h : t ⊆ s) (hp : P ∈ s) (hp' : P ∉ t) :
    simpleBound t ≤ simpleBound s - pt[P] := by
  classical
  rw [le_sub_iff_add_le, ← simpleBound_insert hp']
  exact simpleBound_mono (Finset.insert_subset hp h)

variable [IsCurveOver K F] [IsAlgClosed K]

/-- The weighted sum is linear in the section. -/
noncomputable def residueSum (w : Place K F → K) (s : Finset (Place K F)) (D : Divisor K F) :
    LSpace D →ₗ[K] K :=
  ∑ P ∈ s, w P • evalAtPoint D P

theorem residueSum_apply (w : Place K F → K) (s : Finset (Place K F)) (f : LSpace D) :
    residueSum w s D f = ∑ P ∈ s, w P * evalAtPoint D P f := by
  unfold residueSum
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- Adding unused poles to the allowed simple pole set leaves the sum
unchanged. The two sections represent the same rational function. -/
theorem residueSum_eq_of_subset (w : Place K F → K) (h : t ⊆ s)
    (f : LSpace (D + simpleBound s)) (g : LSpace (D + simpleBound t))
    (he : f.val = g.val) :
    residueSum w s _ f = residueSum w t _ g := by
  rw [residueSum_apply, residueSum_apply]
  have hz (P : Place K F) (hp : P ∈ s) (hp' : P ∉ t) :
      w P * evalAtPoint (D + simpleBound s) P f = 0 := by
    have hv : evalAtPoint (D + simpleBound s) P f = 0 := by
      rw [evalAtPoint_zero_iff, he, add_sub_assoc]
      exact lSpace_mono (add_le_add le_rfl (simpleBound_le_sub h hp hp')) g.property
    rw [hv, mul_zero]
  rw [← Finset.sum_subset h hz]
  refine Finset.sum_congr rfl fun P hp => congrArg (fun c => w P * c) ?_
  apply evalAtPoint_eq_of_coeff _ f.property g.property he
  rw [add_apply, add_apply, simpleBound_one (h hp), simpleBound_one hp]

/-- The evaluation of a function is unchanged at the original points
when one allows one additional simple pole. -/
theorem evalAtPoint_insert [DecidableEq (Place K F)] (hp : P ∉ s) {Q : Place K F}
    (hq : Q ∈ s) (f : LSpace (simpleBound (insert P s))) (g : LSpace (simpleBound s))
    (he : f.val = g.val) :
    evalAtPoint (simpleBound (insert P s)) Q f = evalAtPoint (simpleBound s) Q g := by
  refine evalAtPoint_eq_of_coeff ?_ f.property g.property he
  rw [simpleBound_insert hp, add_apply, Finsupp.single_eq_of_ne, add_zero]
  exact fun h => hp (h ▸ hq)

end AlgebraicCurve.Divisor
