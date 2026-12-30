/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Orders.FinsetOrdSubAlgebraMapEqOne
public import Nyll.AlgebraicCurves.Places.Orders.SeparableAdjoinOrdNeZeroCastNatAbsNeZero
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDegreeOne
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionZeroDivisor
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCanonicalSystems

/-! # A line of reduced sections through a section with a simple zero -/

public section

universe u

open Filter IntermediateField

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {W : Divisor K F}

/-- One can normalize a canonical section at any point. -/
theorem IsCanonicalClass.exists_evalAtPoint_one (hw : IsCanonicalClass W)
    (hg : 0 < genusFF K F) (P : Place K F) :
    ∃ α : LSpace W, evalAtPoint W P α = 1 := by
  apply exists_evalAtPoint_one_of_drop
  have h := hw.riemannRoch P (Finsupp.single P 1)
  rw [degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one] at h
  have hl := ell_single_le_one_of_genus_pos P hg
  rw [hw.2]
  omega

/-- A simple pole gives a separating parameter. For cofinitely many
scalars the translated function has no multiple zero. -/
theorem eventually_simple_translation {P : Place K F} {x : F} (h : P.ord x = -1) :
    ∀ᶠ t : K in cofinite, ∀ Q : Place K F, Q.ord (x - algebraMap K F t) ≤ 1 := by
  have hn : P.ord x ≠ 0 := by omega
  have ht := P.transcendental_of_ord_ne_zero hn
  have hfd := IsCurveOver.finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType ht
  have hs := Place.isSeparable_adjoin_of_ord_ne_zero_of_cast_natAbs_ne_zero x P hn
    (by rw [h, Int.natAbs_neg, Int.natAbs_one, Nat.cast_one]; exact one_ne_zero)
  obtain ⟨s, hs'⟩ :=
    Place.exists_finset_forall_ord_sub_algebraMap_eq_one_of_ord_pos x ht hfd hs
  filter_upwards [s.eventually_cofinite_notMem] with t ht'
  intro Q
  by_contra! hm
  exact hm.ne' (hs' t ht' Q (lt_trans zero_lt_one hm))

/-- A second section avoiding the zero divisor of the first gives a
base-point-free pencil. A single simple zero ensures separability. -/
theorem eventually_reduced_pencil {α β : LSpace W}
    (hb : β.val ≠ 0) {P : Place K F} (hp : (divOf β.val + W : Divisor K F) P = 1)
    (ha : ∀ Q ∈ (divOf β.val + W).support, evalAtPoint W Q α ≠ 0) :
    ∀ᶠ t : K in cofinite, (α + t • β).val ≠ 0 ∧
      ∀ Q, (divOf (α + t • β).val + W : Divisor K F) Q ≤ 1 := by
  have hP : P ∈ (divOf β.val + W).support := Finsupp.mem_support_iff.mpr (by omega)
  have avoid (t : K) (Q : Place K F) (hq : Q ∈ (divOf β.val + W).support) :
      evalAtPoint W Q (α + t • β) ≠ 0 := by
    have hm : 0 ≤ (divOf β.val + W : Divisor K F) Q :=
      (effective_divOf_add_iff hb).mpr β.property Q
    have hq' := Finsupp.mem_support_iff.mp hq
    have hz := (evalAtPoint_zero_iff_pos Q hb).mpr (by omega)
    rw [map_add, map_smul, hz, smul_zero, add_zero]
    exact ha Q hq
  obtain ⟨han, haz⟩ := effective_coeff_of_eval_ne_zero (ha P hP)
  have ho : P.ord (α.val / β.val) = -1 := by
    rw [add_apply, divOf_coeff] at haz hp
    rw [div_eq_mul_inv, P.ord_mul han (inv_ne_zero hb), P.ord_inv]
    omega
  have hi : Function.Injective (fun t : K => -t) := fun _ _ h => neg_injective h
  filter_upwards [hi.tendsto_cofinite.eventually (eventually_simple_translation ho)] with t ht
  have hn := (effective_coeff_of_eval_ne_zero (avoid t P hP)).1
  refine ⟨hn, fun Q => ?_⟩
  by_cases hq : Q ∈ (divOf β.val + W).support
  · rw [(effective_coeff_of_eval_ne_zero (avoid t Q hq)).2]
    exact zero_le_one
  have hzero := Finsupp.notMem_support_iff.mp hq
  rw [add_apply, divOf_coeff] at hzero
  have heq : α.val / β.val - algebraMap K F (-t) = (α + t • β).val / β.val := by
    change α.val / β.val - algebraMap K F (-t) = (α.val + t • β.val) / β.val
    rw [map_neg, sub_neg_eq_add, add_div, Algebra.smul_def, mul_div_cancel_right₀ _ hb]
  have hr := ht Q
  rw [heq, div_eq_mul_inv, Q.ord_mul hn (inv_ne_zero hb), Q.ord_inv] at hr
  rw [add_apply, divOf_coeff]
  omega

end AlgebraicCurve.Divisor
