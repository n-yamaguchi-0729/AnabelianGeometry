/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalData
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionZeroDivisor

/-! # Two coordinate projections of a critical pair -/

public section

namespace AlgebraicCurve.Divisor

open Filter LSpace

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {W x y : Divisor K F} {P Q : Place K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

omit [Algebra.EssFiniteType K F] in
private theorem exists_sections (h : CriticalData W x y P Q) :
    ∃ α β : LSpace W, IsGaussSection x α ∧ IsGaussSection y β := by
  obtain ⟨_, _, _, _, _, _, _, α, β, hα, hβ, _⟩ := h
  rw [sub_right_comm, add_sub_cancel_right, add_sub_cancel_right] at hα
  rw [sub_right_comm, add_sub_cancel_right, sub_add_cancel] at hβ
  exact ⟨α, β, hα, hβ⟩

private theorem critical_eq (hw : IsCanonicalClass W) (h : CriticalData W x y P Q)
    {α β : LSpace W} (hα : IsGaussSection x α) (hβ : IsGaussSection y β) :
    evalAtPoint W P α * evalAtPoint W Q β + evalAtPoint W Q α * evalAtPoint W P β = 0 := by
  obtain ⟨_, _, hx, hy, _, _, _, hc⟩ := h
  have h₁ : x + pt[P] + pt[Q] - pt[P] - pt[Q] = x := by
    rw [sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
  have h₂ : y + pt[P] - pt[Q] - pt[P] + pt[Q] = y := by
    rw [sub_right_comm, add_sub_cancel_right, sub_add_cancel]
  exact (isCriticalPair_iff hw (h₁.symm ▸ hx) (h₂.symm ▸ hy)
    (h₁.symm ▸ hα) (h₂.symm ▸ hβ)).mp hc

omit [Algebra.EssFiniteType K F] in
/-- A nonzero section vanishes at only finitely many places. -/
theorem eventually_evalAtPoint_ne_zero {α : LSpace W} (h : α.val ≠ 0) :
    ∀ᶠ P in cofinite, evalAtPoint W P α ≠ 0 := by
  filter_upwards [(divOf (K := K) α.val + W).support.eventually_cofinite_notMem] with P hp
  intro hz
  exact hp (Finsupp.mem_support_iff.mpr ((evalAtPoint_zero_iff_pos P h).mp hz).ne')

omit [Algebra.EssFiniteType K F] in
private theorem evaluation_combination_ne_zero (h₂ : (2 : K) ≠ 0) {α β : LSpace W}
    (hβ : β.val ≠ 0) (hp : evalAtPoint W P α ≠ 0) :
    (evalAtPoint W P α • β + evalAtPoint W P β • α : LSpace W).val ≠ 0 := by
  intro hz
  have he : evalAtPoint W P α • β + evalAtPoint W P β • α = 0 := Subtype.ext hz
  by_cases h : evalAtPoint W P β = 0
  · rw [h, zero_smul, add_zero] at he
    exact hβ (congrArg Subtype.val ((smul_eq_zero.mp he).resolve_left hp))
  have hv := congrArg (evalAtPoint W P) he
  rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul,
    mul_comm (evalAtPoint W P β), ← two_mul] at hv
  exact mul_ne_zero h₂ (mul_ne_zero hp h) hv

/-- For fixed effective representatives a general first point leaves only finitely many
second points. The exceptional first points can instead be recorded using the second
projection, since there are only finitely many of them. -/
theorem eventually_not_criticalData (hw : IsCanonicalClass W) (h₂ : (2 : K) ≠ 0)
    (x y : Divisor K F) :
    ∀ᶠ P in cofinite, ∀ᶠ Q in cofinite, ¬ CriticalData W x y P Q := by
  by_cases hs : ∃ P Q, CriticalData W x y P Q
  · obtain ⟨P, Q, h⟩ := hs
    obtain ⟨α, β, hα, hβ⟩ := exists_sections h
    refine (eventually_evalAtPoint_ne_zero hα.1).mono fun P hp => ?_
    have hh := evaluation_combination_ne_zero h₂ hβ.1 hp
    refine (eventually_evalAtPoint_ne_zero hh).mono ?_
    intro Q hQ hc
    have he := critical_eq hw hc hα hβ
    apply hQ
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm (evalAtPoint W P β)]
    exact he
  exact Eventually.of_forall fun P => Eventually.of_forall fun Q h => hs ⟨P, Q, h⟩

end AlgebraicCurve.Divisor
