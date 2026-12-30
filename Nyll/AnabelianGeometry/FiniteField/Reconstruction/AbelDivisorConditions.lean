/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDivisorFamily

/-! # Testing inequalities and equality of divisors in families -/

public section

universe u

namespace AlgebraicCurve.Constructible

open Divisor

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K} {D E : I → Divisor K F}
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]

namespace DivisorFamily

theorem le (R : Place K F) (h : DivisorFamily x D) (h' : DivisorFamily x E) :
    Family x (fun i => D i ≤ E i) := by
  change Family x (fun i => ∀ P, D i P ≤ E i P)
  apply Family.forall_point R
  intro J B _ _ y v P hv hp
  exact (h.coeff v P hv hp).rel (h'.coeff v P hv hp) (· ≤ ·)

theorem nonneg (R : Place K F) (h : DivisorFamily x D) :
    Family x (fun i => 0 ≤ D i) :=
  (const x 0).le R h

theorem equal (R : Place K F) (h : DivisorFamily x D) (h' : DivisorFamily x E) :
    Family x (fun i => D i = E i) :=
  ((h.le R h').inter (h'.le R h)).congr fun _ => le_antisymm_iff.symm

end DivisorFamily

/-- The orders of zero are zero by convention. The degree bound therefore
also covers parameters for which the entire section vanishes. -/
theorem LinearFamily.divisor (R : Place K F) {T : Divisor K F} {f : I → LSpace T}
    (hf : LinearFamily x f) :
    DivisorFamily x (fun i => divOf (f i).val) := by
  refine ⟨⟨max 0 (T.degree + degree |T|), ?_⟩, ?_⟩
  · intro i
    by_cases hn : (f i).val = 0
    · refine ⟨0, ?_, ?_⟩
      · rw [hn, divOf_zero, abs_zero]
      · rw [map_zero]
        exact le_max_left _ _
    have hm : 0 ≤ divOf (f i).val + T := (effective_divOf_add_iff hn).mpr (f i).property
    refine ⟨divOf (f i).val + T + |T|, ?_, ?_⟩
    · have h := abs_add_le (divOf (f i).val + T) (-T)
      rw [← sub_eq_add_neg, add_sub_cancel_right, abs_of_nonneg hm, abs_neg] at h
      exact h
    · rw [map_add, map_add, degree_divOf, zero_add]
      exact le_max_right _ _
  · intro J B _ _ y v P hv hp
    exact ((hf.subst hv).order R hp).congr fun _ => (divOf_coeff _ _).symm

end AlgebraicCurve.Constructible
