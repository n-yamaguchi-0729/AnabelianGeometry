/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaFiber

/-! # The residual pencil and the degree-g correspondence outside theta -/

public section

namespace AlgebraicCurve.Divisor

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [IsCurveOver K F]

/-- Subtracting a point from a one-dimensional space leaves a section
exactly at a point of the unique effective divisor. -/
theorem ell_sub_point_pos_iff_mem_support {D E : Divisor K F}
    (hd : ell D = 1) (he : E ∈ completeLinearSystem D) (Q : Place K F) :
    0 < ell (D - Finsupp.single Q 1) ↔ Q ∈ E.support := by
  constructor
  · intro h
    by_contra hn
    have ht := ell_sub_point_lt_of_avoids Q he (Finsupp.notMem_support_iff.mp hn)
    omega
  · intro h
    have hle : Finsupp.single Q 1 ≤ E := by
      intro v
      have hv : 0 ≤ E v := he.1 v
      by_cases hq : v = Q
      · subst v
        rw [Finsupp.single_eq_same]
        have hne := Finsupp.mem_support_iff.mp h
        omega
      · rw [Finsupp.single_eq_of_ne hq]
        exact hv
    exact (ell_pos_iff_completeLinearSystem_nonempty Q _).mpr
      ⟨E - Finsupp.single Q 1,
        (sub_mem_completeLinearSystem_iff _ _ _ (Finsupp.single_nonneg.mpr zero_le_one)).mpr
          ⟨he, hle⟩⟩

omit [IsAlgClosed K] in
/-- Effective representatives do not change the degree. -/
theorem degree_of_mem_completeLinearSystem {D E : Divisor K F}
    (he : E ∈ completeLinearSystem D) : E.degree = D.degree := by
  have h := degree_eq_zero_of_isPrincipal he.2
  rw [map_sub] at h
  exact sub_eq_zero.mp h

/-- A geometric effective divisor has at most its degree many distinct places. -/
theorem support_card_le_degree {D : Divisor K F} (hd : 0 ≤ D) :
    (D.support.card : ℤ) ≤ D.degree := by
  have h (v : Place K F) (hv : v ∈ D.support) : 1 ≤ D v * (v.deg : ℤ) := by
    rw [IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
    have h₁ : 0 ≤ D v := hd v
    have h₂ := Finsupp.mem_support_iff.mp hv
    omega
  rw [degree_eq_sum]
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using Finset.sum_le_sum h

variable [Algebra.EssFiniteType K F]

/-- Outside theta, each point determines a unique effective divisor in
the shifted class. This divisor misses the original point. -/
theorem OutsideTheta.exists_point_residual {B : Divisor K F} (hB : OutsideTheta B)
    (P : Place K F) :
    ∃ Y ∈ completeLinearSystem (B + Finsupp.single P 1),
      Y.degree = genusFF K F ∧ Y P = 0 := by
  obtain ⟨hd, h⟩ := hB.add_point P
  obtain ⟨Y, hy, -⟩ := (ell_eq_one_iff_unique_representative P _).mp h
  refine ⟨Y, hy, (degree_of_mem_completeLinearSystem hy).trans hd, ?_⟩
  apply Finsupp.notMem_support_iff.mp
  intro hp
  have hpos := (ell_sub_point_pos_iff_mem_support h hy P).mpr hp
  rw [add_sub_cancel_right, hB.2] at hpos
  exact lt_irrefl 0 hpos

/-- At fixed P the theta fiber is the intersection of two explicit
effective degree-g divisors on the curve, the residual pencil member
and the unique member of the shifted canonical complement. -/
theorem exists_thetaFiber_residual_intersection {A B W : Divisor K F}
    (hd : A.degree = (genusFF K F : ℤ) + 1) (hA : IsBasePointFreePencil A)
    (hb : OutsideTheta B) (hw : IsCanonicalClass W) (P : Place K F) :
    ∃ X Y : Divisor K F, X ∈ completeLinearSystem (A - Finsupp.single P 1) ∧
      Y ∈ completeLinearSystem (W - B + Finsupp.single P 1) ∧
      X.degree = genusFF K F ∧ Y.degree = genusFF K F ∧ Y P = 0 ∧
      ∀ Q, (P, Q) ∈ thetaFiber A B ↔ Q ∈ X.support ∧ Q ∈ Y.support := by
  obtain ⟨X, hx, -⟩ := (ell_eq_one_iff_unique_representative P _).mp (hA.2 P)
  have hc := hb.canonical_sub P hw
  obtain ⟨Y, hy, hdy, hpy⟩ := hc.exists_point_residual P
  refine ⟨X, Y, hx, hy, ?_, hdy, hpy, ?_⟩
  · rw [degree_of_mem_completeLinearSystem hx, map_sub, hd, degree_single,
      IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one, add_sub_cancel_right]
  · intro Q
    rw [← mem_thetaFiber_swap_iff hw hb.1 P Q]
    change (0 < ell (A - Finsupp.single Q 1 - Finsupp.single P 1) ∧
      0 < ell (W - B - Finsupp.single Q 1 + Finsupp.single P 1)) ↔ _
    rw [sub_right_comm A, show W - B - Finsupp.single Q 1 + Finsupp.single P 1 =
      W - B + Finsupp.single P 1 - Finsupp.single Q 1 by abel,
      ell_sub_point_pos_iff_mem_support (hA.2 P) hx,
      ell_sub_point_pos_iff_mem_support (hc.add_point P).2 hy]

/-- In particular each projection has finite point fibers, even without
any algebraicity of the abstract Abel correspondence. -/
theorem finite_thetaFiber_at_point {A B : Divisor K F}
    (hd : A.degree = (genusFF K F : ℤ) + 1) (hA : IsBasePointFreePencil A)
    (hb : OutsideTheta B) (P : Place K F) :
    {Q | (P, Q) ∈ thetaFiber A B}.Finite := by
  obtain ⟨_, hw⟩ := exists_isCanonicalClass P
  obtain ⟨X, _, -, -, -, -, -, h⟩ := exists_thetaFiber_residual_intersection hd hA hb hw P
  exact X.support.finite_toSet.subset fun Q hQ => ((h Q).mp hQ).1

end AlgebraicCurve.Divisor
