/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Partitioning an effective divisor according to two pointwise alternatives -/

public section

namespace AlgebraicCurve.Divisor

variable {K F A B : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup A] [AddCommGroup B]

private theorem map_eq_zero_of_support (f : Divisor K F →+ A)
    (D : Divisor K F) (h : ∀ p, D p ≠ 0 → f (Finsupp.single p 1) = 0) : f D = 0 := by
  have he := map_finsuppSum f D Finsupp.single
  rw [Finsupp.sum_single] at he
  rw [he, Finsupp.sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [← Finsupp.smul_single_one p (D p), map_zsmul, h p (Finsupp.mem_support_iff.mp hp),
    smul_zero]

/-- If on each point of an effective divisor one of two homomorphisms
vanishes, the divisor has an effective part carrying its entire first
image and having zero second image. -/
theorem exists_effective_part_of_alternative
    (f : Divisor K F →+ A) (g : Divisor K F →+ B)
    (E : Divisor K F) (he : 0 ≤ E)
    (h : ∀ p, E p ≠ 0 → f (Finsupp.single p 1) = 0 ∨ g (Finsupp.single p 1) = 0) :
    ∃ D : Divisor K F, 0 ≤ D ∧ D ≤ E ∧ f D = f E ∧ g D = 0 := by
  classical
  let P (p : Place K F) := f (Finsupp.single p 1) ≠ 0
  let D := E.filter P
  have hd (v : Place K F) : D v = if P v then E v else 0 := Finsupp.filter_apply _ _ _
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [zero_apply, hd]
    split
    · exact he v
    · exact le_rfl
  · intro v
    rw [hd]
    split
    · exact le_rfl
    · exact he v
  · apply sub_eq_zero.mp
    rw [← map_sub]
    apply map_eq_zero_of_support
    intro v hv
    by_contra hn
    apply hv
    rw [sub_apply, hd, ite_eq_left (show P v from hn), sub_self]
  · apply map_eq_zero_of_support
    intro v hv
    rw [hd] at hv
    split at hv
    · rename_i hn
      exact (h v hv).resolve_left hn
    · exact (hv rfl).elim

end AlgebraicCurve.Divisor
