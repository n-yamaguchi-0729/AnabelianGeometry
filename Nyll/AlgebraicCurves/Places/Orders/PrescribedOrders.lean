/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
import Nyll.AlgebraicCurves.Places.Orders.OrdEqFinset

/-! # Prescribing orders and indicator functions by weak approximation -/

@[expose] public section

open AlgebraicCurve

open AlgebraicCurves.Places.Proofs.Place_exists_forall_ord_eq_finset.AlgebraicCurve.WC1bSolAW

namespace AlgebraicCurves.Places.Proofs.PlaceExistsAllOrd.AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

theorem adicValuation_le_exp_neg_iff_le_ord {x : F} (hx : x ≠ 0) (N : ℤ) :
    v.adicValuation x ≤ WithZero.exp (-N) ↔ N ≤ v.ord x :=
  (v.valuation_bound_iff x N).trans (or_iff_right hx)

theorem ord_coe_unit_eq_zero_of_le {v w : Place K F}
    (h : v.toValuationSubring ≤ w.toValuationSubring) (u : v.toValuationSubringˣ) :
    w.ord ((u : v.toValuationSubring) : F) = 0 :=
  w.ord_eq_zero_of_mem_of_inv_mem (h u.val.property)
    (h (Submonoid.inv_mem_of_isUnit (S := v.toValuationSubring) u.isUnit))

theorem exists_mem_and_not_mem {v w : Place K F} (hvw : v ≠ w) :
    ∃ x : F, x ∈ v.toValuationSubring ∧ x ∉ w.toValuationSubring := by
  obtain ⟨x, _, inside, outside⟩ :=
    exists_mem_notMem_of_ne hvw
  exact ⟨x, inside, outside⟩

theorem exists_ord_neg_forall_ord_pos (T : Finset (Place K F)) {v : Place K F}
    (hv : v ∉ T) :
    ∃ z : F, v.ord z < 0 ∧ ∀ w ∈ T, 0 < w.ord z := by
  classical
  obtain ⟨a, _, pos, neg⟩ :=
    exists_separating v T
  refine ⟨a⁻¹, ?_, fun w hw => ?_⟩
  · rw [v.ord_inv, neg_lt_zero]
    exact pos
  · rw [w.ord_inv, neg_pos]
    exact neg w hw (fun eq => hv (eq ▸ hw))

theorem exists_ord_neg_and_ord_pos {v w : Place K F} (hvw : v ≠ w) :
    ∃ a : F, v.ord a < 0 ∧ 0 < w.ord a := by
  obtain ⟨x, _, pos, neg⟩ :=
    exists_ord_pos_ord_neg_of_ne hvw.symm
  exact ⟨x, neg, pos⟩

end AlgebraicCurves.Places.Proofs.PlaceExistsAllOrd.AlgebraicCurve.Place

theorem _root_.AlgebraicCurve.Place.exists_forall_ord_eq {K F : Type*} [Field K] [Field F]
  [Algebra K F]
    (T : Finset (Place K F)) (n : Place K F → ℤ) :
    ∃ f : F, f ≠ 0 ∧ ∀ v ∈ T, v.ord f = n v :=
  Place.exists_forall_ord_eq_finset T n
