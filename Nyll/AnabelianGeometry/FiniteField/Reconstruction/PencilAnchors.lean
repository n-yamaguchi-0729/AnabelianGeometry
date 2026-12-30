/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCanonicalSystems
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelUniqueSystem

/-!
# Choosing two prescribed types of fiber in a complete pencil

Outside the support of any member there is exactly one member through
each point. In particular one can prescribe two zero and pole observations
in any given infinite set, even in a pencil with a fixed divisor.
-/

public section

namespace AlgebraicCurve.Divisor

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [IsCurveOver K F]
  {A : Divisor K F}

private theorem unique_pencil_member (he : ell A = 2) {D : Divisor K F}
    (hd : D ∈ completeLinearSystem A) {P : Place K F} (hp : D P = 0) :
    ∃! B, B ∈ completeLinearSystem A ∧ Finsupp.single P 1 ≤ B := by
  have hhi := ell_sub_point_lt_of_avoids P hd hp
  have hlo := ell_le_ell_sub_single_add_deg A P
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed] at hlo
  exact (ell_sub_eq_one_iff_unique_containing P A _
    (Finsupp.single_nonneg.mpr zero_le_one)).mp (by omega)

/-- Two distinct members through points of an arbitrary infinite set,
each avoiding the point defining the other. -/
theorem exists_pencil_anchors (he : ell A = 2) {U : Set (Place K F)} (hu : U.Infinite) :
    ∃ P ∈ U, ∃ Q ∈ U, ∃ D ∈ completeLinearSystem A, ∃ E ∈ completeLinearSystem A,
      0 < D P ∧ E P = 0 ∧ 0 < E Q ∧ D Q = 0 := by
  obtain ⟨p, -⟩ := hu.nonempty
  obtain ⟨B, hb⟩ := (ell_pos_iff_completeLinearSystem_nonempty p A).mp (by omega)
  obtain ⟨P, hp, hp'⟩ := (hu.sdiff B.support.finite_toSet).nonempty
  obtain ⟨D, ⟨hd, hP⟩, huniq⟩ :=
    unique_pencil_member he hb (Finsupp.notMem_support_iff.mp hp')
  obtain ⟨Q, hq, hq'⟩ := (hu.sdiff D.support.finite_toSet).nonempty
  have hdq := Finsupp.notMem_support_iff.mp hq'
  obtain ⟨E, ⟨hE, hQ⟩, -⟩ := unique_pencil_member he hd hdq
  have hdp : 0 < D P := by
    have h := hP P
    rw [Finsupp.single_eq_same] at h
    omega
  have heq : 0 < E Q := by
    have h := hQ Q
    rw [Finsupp.single_eq_same] at h
    omega
  refine ⟨P, hp, Q, hq, D, hd, E, hE, hdp, ?_, heq, hdq⟩
  by_contra hn
  have hle : Finsupp.single P 1 ≤ E := by
    intro v
    by_cases hv : v = P
    · subst v
      have hnn : 0 ≤ E P := hE.1 P
      rw [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hv]
      exact hE.1 v
  rw [huniq E ⟨hE, hle⟩, hdq] at heq
  exact lt_irrefl _ heq

omit [IsAlgClosed K] [IsCurveOver K F] in
/-- Two members determine a rational coordinate. The functions for the
two reciprocal charts are sections of the respective opposite members. -/
theorem exists_coordinate_of_pencil_anchors {D E : Divisor K F}
    (hd : D ∈ completeLinearSystem A) (he : E ∈ completeLinearSystem A)
    {P Q : Place K F} (hp : 0 < D P) (hp' : E P = 0) (hq : 0 < E Q) (hq' : D Q = 0) :
    ∃ x : F, x ∈ LSpace D ∧ x⁻¹ ∈ LSpace E ∧ P.ord x < 0 ∧ Q.ord x⁻¹ < 0 := by
  have hpr : IsPrincipal (E - D) := by
    rw [← sub_sub_sub_cancel_right E D A]
    exact mem_principal.mp (principal.sub_mem (mem_principal.mpr he.2) (mem_principal.mpr hd.2))
  obtain ⟨x, -, ho⟩ := hpr
  refine ⟨x, mem_lSpace_iff_ord.mpr (.inr ?_), mem_lSpace_iff_ord.mpr (.inr ?_), ?_, ?_⟩
  · intro v
    have h : 0 ≤ E v := he.1 v
    rw [← ho, sub_apply]
    omega
  · intro v
    have h : 0 ≤ D v := hd.1 v
    rw [v.ord_inv, ← ho, sub_apply]
    omega
  · rw [← ho, sub_apply, hp']
    omega
  · rw [Q.ord_inv, ← ho, sub_apply, hq']
    omega

end AlgebraicCurve.Divisor
