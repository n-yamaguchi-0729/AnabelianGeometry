/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilOpposite
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilRatios
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilFiniteValues
public import Nyll.AlgebraicCurves.Divisors.Principal.PrincipalHom
import Mathlib.Tactic.LinearCombination

/-! # Opposite ratios as affine reflections on the parameter line -/

public section

namespace AlgebraicCurve.Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  {P Q : Place K F} {x : F}

/-- A pole persists after subtraction of every finite scalar. -/
theorem sub_scalar_ne_zero_at_pole (hp : P.ord x < 0) (a : K) :
    x - algebraMap K F a ≠ 0 := by
  intro h
  have ha := (Place.ord_sub_scalar_of_pole hp a).trans_lt hp
  rw [h, Place.ord_zero] at ha
  exact lt_irrefl _ ha

/-- Any two finite fibers have quotient of leading terms one at a pole. -/
theorem quotient_value_at_pole (hp : P.ord x < 0) (a b : K) :
    P.HasValue ((x - algebraMap K F a) / (x - algebraMap K F b)) 1 := by
  have h := quotient_value (Place.hasValue_ratio_at_pole hp a)
    (Place.hasValue_ratio_at_pole hp b) one_ne_zero
  rwa [div_div_div_cancel_right₀ (sub_scalar_ne_zero_at_pole hp 1), div_one] at h

variable [IsAlgClosed K] [IsCurveOver K F]

omit [IsAlgClosed K] in
/-- Send a scalar to its member of a pencil, keeping the fixed divisor. -/
theorem pencil_member_of_value {D A : Divisor K F} (hd : D ∈ completeLinearSystem A)
    (hx : x ∈ LSpace D) (hp : P.ord x < 0) (a : K) :
    divOf (x - algebraMap K F a) + D ∈ completeLinearSystem A := by
  have hne := sub_scalar_ne_zero_at_pole hp a
  have hm := (LSpace D).sub_mem hx ((lSpace_mono hd.1) (algebraMap_mem_lSpace_zero a))
  constructor
  · intro v
    have h := (mem_lSpace_iff_ord.mp hm).resolve_left hne v
    rw [zero_apply, add_apply, divOf_coeff]
    omega
  · rw [add_sub_assoc]
    exact mem_principal.mp (principal.add_mem (divOf_mem_principal hne)
      (mem_principal.mpr hd.2))

/-- Distinct scalar values give distinct members, without discarding
a possible fixed part. -/
theorem injective_pencil_member (D : Divisor K F) (hp : P.ord x < 0) :
    Function.Injective (fun t : K => divOf (x - algebraMap K F t) + D) := by
  intro a b hab
  obtain ⟨v, hv⟩ := Place.exists_hasValue_of_pole hp a
  have he : v.ord (x - algebraMap K F a) = v.ord (x - algebraMap K F b) := by
    rw [← divOf_coeff (K := K), ← divOf_coeff (K := K), add_right_cancel hab]
  apply hv.unique
  rw [Place.hasValue_iff_vanishesAt_sub, Place.vanishesAt_iff] at hv ⊢
  exact Or.inr (he ▸ hv.resolve_left (sub_scalar_ne_zero_at_pole hp a))

/-- In the chart whose pole is P, two members test as opposites at
P and Q exactly when the value at Q is their midpoint. -/
theorem oppositeAt_pencil_iff (D : Divisor K F) (hp : P.ord x < 0)
    {m : K} (hq : Q.HasValue x m) (a b : K) (hb : m ≠ b) :
    OppositeAt (divOf (x - algebraMap K F a) + D)
      (divOf (x - algebraMap K F b) + D) P Q ↔ a + b = 2 * m := by
  have ha' := sub_scalar_ne_zero_at_pole hp a
  have hb' := sub_scalar_ne_zero_at_pole hp b
  have hv := quotient_value (hq.sub (Q.hasValue_algebraMap a))
    (hq.sub (Q.hasValue_algebraMap b)) (sub_ne_zero.mpr hb)
  rw [oppositeAt_iff_of_values (div_ne_zero ha' hb') (fun v => by
    rw [add_sub_add_right_eq_sub, sub_apply, divOf_coeff, divOf_coeff,
      div_eq_mul_inv, v.ord_mul ha' (inv_ne_zero hb'), v.ord_inv, sub_eq_add_neg])
    (quotient_value_at_pole hp a b) hv one_ne_zero, div_eq_iff (sub_ne_zero.mpr hb)]
  constructor
  · intro e
    linear_combination -e
  · intro e
    linear_combination -e

end AlgebraicCurve.Divisor
