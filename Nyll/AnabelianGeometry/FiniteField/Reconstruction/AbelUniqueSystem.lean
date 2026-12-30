/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelIndependentPoints

/-! # Unique representatives of complete linear systems and imposed divisors -/

public section

namespace AlgebraicCurve.Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Imposing an effective divisor is the same as subtracting it from
every effective representative containing it. -/
theorem sub_mem_completeLinearSystem_iff (A B E : Divisor K F) (hb : 0 ≤ B) :
    E - B ∈ completeLinearSystem (A - B) ↔ E ∈ completeLinearSystem A ∧ B ≤ E := by
  change 0 ≤ E - B ∧ IsPrincipal (E - B - (A - B)) ↔
    (0 ≤ E ∧ IsPrincipal (E - A)) ∧ B ≤ E
  rw [sub_nonneg, sub_sub_sub_cancel_right]
  exact ⟨fun h => ⟨⟨hb.trans h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

/-- Adding back the imposed divisor recovers an effective representative
of the original class. -/
theorem add_mem_completeLinearSystem_of_sub {A B E : Divisor K F} (hb : 0 ≤ B)
    (he : E ∈ completeLinearSystem (A - B)) :
    E + B ∈ completeLinearSystem A ∧ B ≤ E + B :=
  (sub_mem_completeLinearSystem_iff A B (E + B) hb).mp (by rw [add_sub_cancel_right]; exact he)

variable [IsAlgClosed K] [IsCurveOver K F]

omit [IsAlgClosed K] [IsCurveOver K F] in
private theorem sub_point_nonneg {A : Divisor K F} (hA : 0 ≤ A)
    (p : Place K F) (n : ℤ) (hn : n ≤ A p) : 0 ≤ A - Finsupp.single p n := by
  apply sub_nonneg.mpr
  intro v
  by_cases h : v = p
  · subst v
    rw [Finsupp.single_eq_same]
    exact hn
  · rw [Finsupp.single_eq_of_ne h]
    exact hA v

/-- If two effective representatives differ at one point, subtracting the
common multiplicity there leaves two distinct vanishing conditions. -/
private theorem le_of_ell_one {D A B : Divisor K F} (h : ell D = 1)
    (ha : A ∈ completeLinearSystem D) (hb : B ∈ completeLinearSystem D) : A ≤ B := by
  have : Module.Finite K (LSpace D) := Module.finite_of_finrank_pos
    (show 0 < ell D by rw [h]; exact Nat.one_pos)
  intro v
  by_contra! hlt
  let E : Divisor K F := Finsupp.single v (B v)
  have he : 0 ≤ E := Finsupp.single_nonneg.mpr (hb.1 v)
  have hle : ell (D - E) ≤ ell D :=
    Submodule.finrank_mono (lSpace_mono (sub_le_self _ he))
  have hb' := (sub_mem_completeLinearSystem_iff D E B he).mpr
    ⟨hb, sub_nonneg.mp (sub_point_nonneg hb.1 v (B v) le_rfl)⟩
  have hdrop := ell_sub_point_lt_of_avoids v hb' (by
    unfold E
    rw [sub_apply, Finsupp.single_eq_same, sub_self])
  have ha' := (sub_mem_completeLinearSystem_iff D E A he).mpr
    ⟨ha, sub_nonneg.mp (sub_point_nonneg ha.1 v (B v) hlt.le)⟩
  have ht : 0 ≤ A - E - Finsupp.single v 1 := by
    apply sub_point_nonneg ha'.1
    unfold E
    rw [sub_apply, Finsupp.single_eq_same]
    omega
  have hp : 0 < ell (D - E - Finsupp.single v 1) :=
    (ell_pos_iff_completeLinearSystem_nonempty v _).mpr
      ⟨A - E - Finsupp.single v 1,
        (sub_mem_completeLinearSystem_iff _ _ _ (Finsupp.single_nonneg.mpr zero_le_one)).mpr
          ⟨ha', sub_nonneg.mp ht⟩⟩
  omega

/-- A class has exactly one effective representative if and only if its
space of sections is one-dimensional. -/
theorem ell_eq_one_iff_unique_representative (p : Place K F) (D : Divisor K F) :
    ell D = 1 ↔ ∃! E, E ∈ completeLinearSystem D := by
  constructor
  · intro h
    obtain ⟨E, he⟩ := (ell_pos_iff_completeLinearSystem_nonempty p D).mp (by omega)
    exact ⟨E, he, fun B hb => le_antisymm (le_of_ell_one h hb he) (le_of_ell_one h he hb)⟩
  · rintro ⟨E, he, hu⟩
    have : Infinite (Place K F) := IsCurveOver.infinite_places p
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset E.support
    have hz : ¬ 0 < ell (D - Finsupp.single v 1) := by
      intro hpos
      obtain ⟨B, hb⟩ := (ell_pos_iff_completeLinearSystem_nonempty v _).mp hpos
      obtain ⟨ha, hle⟩ := add_mem_completeLinearSystem_of_sub
        (Finsupp.single_nonneg.mpr zero_le_one) hb
      rw [hu _ ha] at hle
      have h := hle v
      rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hv] at h
      omega
    have hpos := (ell_pos_iff_completeLinearSystem_nonempty p D).mpr ⟨E, he⟩
    have h := ell_le_ell_sub_single_add_deg D v
    rw [IsCurveOver.deg_eq_one_of_isAlgClosed] at h
    omega

/-- The same dimension-one criterion for representatives required to
contain a specified effective divisor, including multiplicities. -/
theorem ell_sub_eq_one_iff_unique_containing (p : Place K F) (A B : Divisor K F) (hb : 0 ≤ B) :
    ell (A - B) = 1 ↔ ∃! E, E ∈ completeLinearSystem A ∧ B ≤ E := by
  rw [ell_eq_one_iff_unique_representative p]
  constructor
  · rintro ⟨E, he, hu⟩
    refine ⟨E + B, add_mem_completeLinearSystem_of_sub hb he, ?_⟩
    intro T ht
    exact (sub_eq_iff_eq_add.mp (hu (T - B)
      ((sub_mem_completeLinearSystem_iff A B T hb).mpr ht)))
  · rintro ⟨E, he, hu⟩
    refine ⟨E - B, (sub_mem_completeLinearSystem_iff A B E hb).mpr he, ?_⟩
    intro T ht
    exact eq_sub_iff_add_eq.mpr (hu (T + B) (add_mem_completeLinearSystem_of_sub hb ht))

end AlgebraicCurve.Divisor
