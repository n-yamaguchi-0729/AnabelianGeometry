/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDivisorConditions
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelRationalFamily

/-! # Moving poles and divisors of rational functions -/

public section

universe u

namespace AlgebraicCurve.Constructible

open Divisor

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K} {f : I → F}

theorem LinearFamily.pole_bound (h : LinearFamily x f) :
    ∃ D : Divisor K F, ∀ i, f i ∈ LSpace D := by
  induction h with
  | const c =>
    refine ⟨-divOf c, fun _ => ?_⟩
    by_cases hc : c = 0
    · exact mem_lSpace_iff_ord.mpr (.inl hc)
    · apply (effective_divOf_add_iff hc).mp
      rw [add_neg_cancel]
  | add _ _ ih ih' =>
    obtain ⟨D, hd⟩ := ih
    obtain ⟨E, he⟩ := ih'
    exact ⟨D ⊔ E, fun i => (LSpace (D ⊔ E)).add_mem
      (lSpace_mono le_sup_left (hd i)) (lSpace_mono le_sup_right (he i))⟩
  | smul _ _ ih =>
    obtain ⟨D, hd⟩ := ih
    exact ⟨D, fun i => (LSpace D).smul_mem _ (hd i)⟩

variable [IsAlgClosed K] [Algebra.EssFiniteType K F]

theorem LinearFamily.divOf_family (R : Place K F) (hf : LinearFamily x f) :
    DivisorFamily x (fun i => divOf (f i)) := by
  obtain ⟨D, hd⟩ := hf.pole_bound
  let a : I → LSpace D := fun i => ⟨f i, hd i⟩
  have ha : LinearFamily x a := to_submodule hf
  exact ha.divisor R

namespace RationalFamily

theorem divisor (R : Place K F) (hf : RationalFamily x f) :
    DivisorFamily x (fun i => divOf (f i)) := by
  classical
  obtain ⟨a, b, ha, hb, h⟩ := hf
  have hz : Family x (fun i => a i = 0) := ha.zero
  let c := fun i => if a i = 0 then (0 : K) else 1
  have hc : Scalar x c :=
    Scalar.branch hz (Scalar.const x 0) (Scalar.const x 1)
      (fun _ hi => ite_eq_left hi) (fun _ hi => ite_eq_right hi)
  refine ((ha.divOf_family R).sub ((hb.smul hc).divOf_family R)).congr ?_
  intro i
  change divOf (K := K) (a i) - divOf (c i • b i) = divOf (f i)
  by_cases hf' : f i = 0
  · have ha' : a i = 0 := (h i).2.symm.trans (by rw [hf', zero_mul])
    unfold c
    rw [ite_eq_left ha', zero_smul, ha', hf', divOf_zero, sub_zero]
  · have ha' := (h i).2.symm.trans_ne (mul_ne_zero hf' (h i).1)
    unfold c
    rw [ite_eq_right ha', one_smul, ← (h i).2, divOf_mul hf' (h i).1, add_sub_cancel_right]

theorem mem_lSpace (R : Place K F) (hf : RationalFamily x f)
    {D : I → Divisor K F} (hd : DivisorFamily x D) :
    Family x (fun i => f i ∈ LSpace (D i)) := by
  refine (hf.zero.union (((hf.divisor R).add hd).nonneg R)).congr ?_
  intro i
  by_cases hn : f i = 0
  · exact iff_of_true (Or.inl hn) (mem_lSpace_iff_ord.mpr (.inl hn))
  · exact (or_iff_right hn).trans (effective_divOf_add_iff hn)

theorem regular (R : Place K F) (hf : RationalFamily x f)
    {P : I → Place K F} (hp : PointFamily x P) :
    Family x (fun i => f i ∈ (P i).toValuationSubring) := by
  have ho := (hf.divisor R).coeff id P (Coordinates.identity x) hp
  refine (ho.test (fun _ m => 0 ≤ m) (fun m => Family.const x (0 ≤ m))).congr ?_
  intro i
  change 0 ≤ divOf (K := K) (f i) (P i) ↔ _
  rw [divOf_coeff]
  exact (P i).integral_iff_order.symm

end RationalFamily

end AlgebraicCurve.Constructible
