/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Set.Finite.Lemmas
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Places.Orders.FinsetOrdSubAlgebraMapEqOne
public import Nyll.AlgebraicCurves.Places.Orders.OrdSubAlgebraMapPosTranscendental
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionZeroDivisor
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaGauss
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CompletePencilSeparable

/-! # Finding simple zeros in linear systems with at least two sections -/

public section

universe u

open Filter IntermediateField

namespace AlgebraicCurve.Divisor

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] {H W : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- A minimal effective subdivisor supporting two sections supports
exactly two, since removing a geometric point costs at most one section. -/
theorem exists_subdivisor_pencil (p : Place K F) (hh : 0 ≤ H) (he : 2 ≤ ell H) :
    ∃ D : Divisor K F, 0 ≤ D ∧ D ≤ H ∧ ell D = 2 := by
  classical
  let S := {D : Divisor K F | 0 ≤ D ∧ D ≤ H ∧ 2 ≤ ell D}
  have hf : S.Finite := (Set.finite_Icc 0 H).subset fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨D, ⟨hd, hDH, hd'⟩, hmin⟩ :=
    Set.exists_min_image S (fun D => D.degree) hf ⟨H, hh, le_rfl, he⟩
  have hn : D ≠ 0 := by
    intro hz
    have hc := constantsAreBase_of_deg_eq_one p (IsCurveOver.deg_eq_one_of_isAlgClosed p)
    rw [hz, ell_zero_eq_one_of_constantsAreBase hc] at hd'
    omega
  obtain ⟨P, hp⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hP : 1 ≤ D P := by
    have hp' := Finsupp.mem_support_iff.mp hp
    have hp'' : 0 ≤ D P := hd P
    omega
  refine ⟨D, hd, hDH, ?_⟩
  have hb := ell_le_ell_sub_single_add_deg D P
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed] at hb
  by_contra hne
  have hmem : D - pt[P] ∈ S :=
    ⟨effective_sub_point hd P hP,
      (sub_le_self D (Finsupp.single_nonneg.mpr zero_le_one)).trans hDH, by omega⟩
  have hle : degree D ≤ degree (D - pt[P]) := hmin _ hmem
  rw [map_sub, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
    Nat.cast_one, mul_one] at hle
  omega

/-- A section of a pencil vanishing away from the original divisor
is a nonconstant function in the effective presentation. -/
private theorem exists_pencil_function (p : Place K F) (he : ell H = 2) :
    ∃ x ∈ LSpace H, Transcendental K x := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places p
  obtain ⟨P, hp⟩ := Infinite.exists_notMem_finset H.support
  have h := ell_le_ell_sub_single_add_deg H P
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed] at h
  obtain ⟨E, hE⟩ := (ell_pos_iff_completeLinearSystem_nonempty P (H - pt[P])).mp (by omega)
  obtain ⟨hY, hle⟩ :=
    add_mem_completeLinearSystem_of_sub (Finsupp.single_nonneg.mpr zero_le_one) hE
  obtain ⟨x, hn, hx⟩ := isPrincipal_iff_eq_divOf.mp hY.2
  have heq : divOf x + H = E + pt[P] := by rw [← hx, sub_add_cancel]
  have hP := hle P
  rw [Finsupp.single_eq_same, ← heq, add_apply, divOf_coeff,
    Finsupp.notMem_support_iff.mp hp, add_zero] at hP
  exact ⟨x, (effective_divOf_add_iff hn).mp (heq.symm ▸ hY.1),
    P.transcendental_of_ord_ne_zero (by omega)⟩

variable [Algebra.EssFiniteType K F]

/-- A general fiber of a separating coordinate is simple and avoids
the support of any preassigned divisor. -/
theorem exists_simple_fiber_avoiding (x : F) (ht : Transcendental K x)
    (hs : Algebra.IsSeparable K⟮x⟯ F) (H : Divisor K F) :
    ∃ (a : K) (P : Place K F), P.ord (x - algebraMap K F a) = 1 ∧ H P = 0 := by
  classical
  have : FiniteDimensional K⟮x⟯ F :=
    IsCurveOver.finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType ht
  obtain ⟨s, h⟩ := Place.exists_finset_forall_ord_sub_algebraMap_eq_one_of_ord_pos
    x ht ‹FiniteDimensional K⟮x⟯ F› hs
  have hb : (⋃ P ∈ H.support, {a : K | P.HasValue x a}).Finite :=
    H.support.finite_toSet.biUnion fun _ _ =>
      Set.Subsingleton.finite fun _ ha _ hb => Place.HasValue.unique ha hb
  obtain ⟨a, ha, ha'⟩ :=
    (s.eventually_cofinite_notMem.and hb.eventually_cofinite_notMem).exists
  obtain ⟨P, hp⟩ := Place.exists_ord_sub_algebraMap_pos_of_transcendental x ht a
  refine ⟨a, P, h a ha P hp, Finsupp.notMem_support_iff.mp fun hP => ha' ?_⟩
  refine Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hP, ?_⟩⟩
  exact (P.hasValue_iff_vanishesAt_sub _ _).mpr (P.vanishesAt_iff.mpr (.inr hp))

/-- A linear system of dimension at least one has a member with a simple
zero. The separating subpencil argument works in every characteristic. -/
theorem exists_section_simple_zero (p : Place K F) (he : 2 ≤ ell W) :
    ∃ (β : LSpace W) (P : Place K F), β.val ≠ 0 ∧ (divOf β.val + W : Divisor K F) P = 1 := by
  obtain ⟨H, hH⟩ := (ell_pos_iff_completeLinearSystem_nonempty p W).mp (by omega)
  obtain ⟨D, hd, hDH, he'⟩ :=
    exists_subdivisor_pencil p hH.1 ((ell_eq_of_isPrincipal_sub hH.2).symm ▸ he)
  obtain ⟨x, hx, ht⟩ := exists_pencil_function p he'
  obtain ⟨a, P, hp, hp'⟩ :=
    exists_simple_fiber_avoiding x ht (isSeparable_of_complete_pencil hd he' hx ht) H
  obtain ⟨f, hf, hf'⟩ := isPrincipal_iff_eq_divOf.mp hH.2
  have hn : x - algebraMap K F a ≠ 0 := by
    intro hz
    rw [hz, Place.ord_zero] at hp
    exact zero_ne_one hp
  have hm : x - algebraMap K F a ∈ LSpace H :=
    (LSpace H).sub_mem (lSpace_mono hDH hx) (lSpace_mono hH.1 (algebraMap_mem_lSpace_zero a))
  have hz : divOf ((x - algebraMap K F a) * f) + W = divOf (x - algebraMap K F a) + H := by
    rw [divOf_mul hn hf, add_assoc, ← hf', sub_add_cancel]
  have hb := mul_ne_zero hn hf
  have hb' : (x - algebraMap K F a) * f ∈ LSpace W := by
    apply (effective_divOf_add_iff hb).mp
    rw [hz]
    exact (effective_divOf_add_iff hn).mpr hm
  refine ⟨⟨_, hb'⟩, P, hb, ?_⟩
  change (divOf ((x - algebraMap K F a) * f) + W : Divisor K F) P = 1
  rw [hz, add_apply, divOf_coeff, hp, hp', add_zero]

end AlgebraicCurve.Divisor
