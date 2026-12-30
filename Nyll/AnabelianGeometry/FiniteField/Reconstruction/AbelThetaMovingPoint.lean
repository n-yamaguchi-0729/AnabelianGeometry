/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaIntersection

/-! # Adding and subtracting points away from the Gauss divisor -/

public section

namespace AlgebraicCurve.Divisor

open Filter

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] {X H D : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

omit [IsAlgClosed K] [IsCurveOver K F] in
theorem mem_own_completeLinearSystem (hd : 0 ≤ D) : D ∈ completeLinearSystem D := by
  refine ⟨hd, ?_⟩
  rw [sub_self]
  exact mem_principal.mp (AddSubgroup.zero_mem _)

omit [IsAlgClosed K] [IsCurveOver K F] in
theorem GaussIncidence.coeff_eq_zero (h : GaussIncidence X H) {P : Place K F}
    (hp : H P = 0) : X P = 0 := by
  have hl : 0 ≤ X P := h.2.1 P
  have hu : X P ≤ H P := h.2.2.2 P
  omega

variable [Algebra.EssFiniteType K F]

/-- Adding a point off the Gauss divisor leaves the effective
representative unique and gives degree g. -/
theorem GaussIncidence.add_point (h : GaussIncidence X H) {P : Place K F}
    (hp : H P = 0) :
    degree (X + pt[P]) = genusFF K F ∧ ell (X + pt[P]) = 1 := by
  have hc := h.complement P
  have hz : (H - X) P = 0 := hc.coeff_eq_zero hp
  have hlt := ell_sub_point_lt_of_avoids P (mem_own_completeLinearSystem hc.2.1) hz
  rw [hc.1.2] at hlt
  have hd : degree (X + pt[P]) = genusFF K F := by
    rw [map_add, h.1.1, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one,
      mul_one, sub_add_cancel]
  have hr := h.2.2.1.riemannRoch P (X + pt[P])
  rw [hd, ← sub_sub] at hr
  exact ⟨hd, by omega⟩

/-- The second theta parameter is outside theta if the original points
are distinct and both avoid the Gauss divisor. -/
theorem GaussIncidence.outsideTheta (h : GaussIncidence X H) {P Q : Place K F}
    (hp : H P = 0) (hq : H Q = 0) (hne : P ≠ Q) :
    OutsideTheta (X + pt[P] - pt[Q]) := by
  obtain ⟨hd, he⟩ := h.add_point hp
  have hz : (X + pt[P]) Q = 0 := by
    rw [add_apply, h.coeff_eq_zero hq, Finsupp.single_eq_of_ne hne.symm, zero_add]
  have hlt := ell_sub_point_lt_of_avoids Q (mem_own_completeLinearSystem
    (add_nonneg h.2.1 (Finsupp.single_nonneg.mpr zero_le_one))) hz
  refine ⟨?_, by omega⟩
  rw [map_sub, hd, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]

/-- A point can be added to a regular effective theta divisor with
no gain in dimension, away from finitely many choices. -/
theorem IsThetaStar.eventually_add_point (p : Place K F)
    (h : IsThetaStar X) (hx : 0 ≤ X) :
    ∀ᶠ P in cofinite, degree (X + pt[P]) = genusFF K F ∧ ell (X + pt[P]) = 1 := by
  obtain ⟨H, hH, -⟩ := existsUnique_gaussIncidence p h hx
  filter_upwards [H.support.eventually_cofinite_notMem] with P hp
  exact hH.add_point (Finsupp.notMem_support_iff.mp hp)

end AlgebraicCurve.Divisor
