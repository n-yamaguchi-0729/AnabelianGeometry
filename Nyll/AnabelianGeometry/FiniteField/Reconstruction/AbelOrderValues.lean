/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Int.Interval
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFiniteValues
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMovingSectionOrder

/-! # Finite partitions by the order of a moving rational section -/

public section

universe u

namespace AlgebraicCurve.Constructible

open Divisor

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K} {D : Divisor K F}
  {P : I → Place K F}

theorem PointFamily.coeff (h : PointFamily x P) (D : Divisor K F) :
    FiniteValues x (fun i => D (P i)) := by
  refine ⟨D.finite_range.subset ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨P i, rfl⟩
  · intro m
    by_cases hm : m = 0
    · subst m
      exact (h.finite D.support.finite_toSet).compl.congr fun _ => Finsupp.notMem_support_iff
    · have hf : {Q | D Q = m}.Finite := by
        refine D.support.finite_toSet.subset ?_
        intro Q hQ
        change D Q = m at hQ
        exact Finsupp.mem_support_iff.mpr (hQ.trans_ne hm)
      exact h.finite hf

variable [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
  {f : I → LSpace D}

theorem LinearFamily.weightedOrder (R : Place K F) (hf : LinearFamily x f)
    (hP : PointFamily x P) :
    FiniteValues x (fun i => (divOf (K := K) (f i).val + D) (P i)) := by
  refine ⟨(D.finite_range.union (Set.finite_Icc 0 D.degree)).subset ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    by_cases hn : (f i).val = 0
    · left
      refine ⟨P i, ?_⟩
      change D (P i) = (divOf (K := K) (f i).val + D) (P i)
      rw [hn, divOf_zero, zero_add]
    · right
      have hd := (effective_divOf_add_iff hn).mpr (f i).property
      have he := coeff_le_degree_of_effective hd (P i)
      rw [map_add, degree_divOf, zero_add] at he
      exact ⟨hd (P i), he⟩
  · intro m
    refine hf.value.zero.branch ((hP.coeff D).fiber m) (hf.order_exact R hP m) ?_ ?_
    · intro i hi
      rw [hi, divOf_zero, zero_add]
    · intro i hi
      exact ⟨fun he => ⟨hi, he⟩, fun he => he.2⟩

theorem LinearFamily.order (R : Place K F) (hf : LinearFamily x f)
    (hP : PointFamily x P) : FiniteValues x (fun i => (P i).ord (f i).val) := by
  refine ((hf.weightedOrder R hP).combine (hP.coeff D) (· - ·)).congr ?_
  intro i
  rw [add_apply, add_sub_cancel_right, divOf_coeff]

end AlgebraicCurve.Constructible
