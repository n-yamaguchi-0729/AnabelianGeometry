/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardZero
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqFinset

/-!
# Divisor representatives away from a prescribed finite set
-/

@[expose] public section

namespace AlgebraicCurve.Pic0

/-- Approximation moves any degree-zero divisor class away from finitely many places. -/
theorem exists_mk_eq_forall_notMem_support
    {K F : Type*} [Field K] [Field F] [Algebra K F] [HasPrincipalDivisors K F]
    (x : Pic0 K F) (S : Finset (Place K F)) :
    ∃ D : Divisor.degZero (K := K) (F := F),
      Pic0.mk D = x ∧ ∀ v ∈ (D : Divisor K F).support, v ∉ S := by
  rcases Pic0.mk_surjective x with ⟨representative, hclass⟩
  rcases Place.exists_forall_ord_eq_finset S
      (fun v => -((representative : Divisor K F) v)) with ⟨f, hf, horder⟩
  rcases HasPrincipalDivisors.exists_divisor (K := K) (F := F) f hf with
    ⟨adjustment, hcoeff, hdegree⟩
  let principalAdjustment : Divisor.degZero (K := K) (F := F) :=
    ⟨adjustment, Divisor.mem_degZero.mpr hdegree⟩
  have hadjustment : Pic0.mk principalAdjustment = 0 :=
    (Pic0.mk_eq_zero_iff principalAdjustment).mpr ⟨f, hf, hcoeff⟩
  refine ⟨representative + principalAdjustment, ?_, ?_⟩
  · rw [Pic0.mk_add, hclass, hadjustment, add_zero]
  · intro v hsupport hvS
    have hvanish : ((representative + principalAdjustment : Divisor.degZero) : Divisor K F) v =
      0 := by
      change (representative : Divisor K F) v + adjustment v = 0
      rw [hcoeff v, horder v hvS, add_neg_cancel]
    exact (Finsupp.notMem_support_iff.mpr hvanish) hsupport

end AlgebraicCurve.Pic0
