/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaGauss

/-! # The two theta conditions on pairs of points -/

@[expose] public section

namespace AlgebraicCurve.Divisor

variable {K F L : Type*} [Field K] [Field F] [Algebra K F]

/-- A complete pencil with no base point. -/
def IsBasePointFreePencil (A : Divisor K F) : Prop :=
  ell A = 2 ∧ ∀ P, ell (A - Finsupp.single P 1) = 1

/-- A degree genus-minus-one class outside the theta divisor. -/
def OutsideTheta (B : Divisor K F) : Prop :=
  B.degree = (genusFF K F : ℤ) - 1 ∧ ell B = 0

/-- The point support of the fiber of (x,y,P,Q) ↦ (x+P+Q,y+P−Q).
The inputs restore the base-point shifts in degrees g+1 and g−1.
For any pair the two theta classes x and y are forced. -/
def thetaFiber (A B : Divisor K F) : Set (Place K F × Place K F) :=
  {t | 0 < ell (A - Finsupp.single t.1 1 - Finsupp.single t.2 1) ∧
    0 < ell (B - Finsupp.single t.1 1 + Finsupp.single t.2 1)}

/-- No pair on the diagonal occurs over a second class outside theta. -/
theorem OutsideTheta.ne_of_mem {A B : Divisor K F} (hB : OutsideTheta B)
    {P Q : Place K F} (h : (P, Q) ∈ thetaFiber A B) : P ≠ Q := by
  rintro rfl
  have ht : 0 < ell (B - Finsupp.single P 1 + Finsupp.single P 1) := h.2
  rw [sub_add_cancel, hB.2] at ht
  exact lt_irrefl 0 ht

variable [IsAlgClosed K] [IsCurveOver K F]

/-- Imposing one more point on a one-dimensional system can only leave
dimension zero or one. In the latter case the residual class is regular. -/
theorem isThetaStar_sub_point_iff {D : Divisor K F} (hd : D.degree = genusFF K F)
    (h : ell D = 1) (P : Place K F) :
    IsThetaStar (D - Finsupp.single P 1) ↔ 0 < ell (D - Finsupp.single P 1) := by
  have : Module.Finite K (LSpace D) := Module.finite_of_finrank_pos
    (show 0 < ell D by rw [h]; exact Nat.one_pos)
  have hle : ell (D - Finsupp.single P 1) ≤ ell D :=
    Submodule.finrank_mono (lSpace_mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)))
  unfold IsThetaStar
  rw [map_sub, hd, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  omega

variable [Algebra.EssFiniteType K F]

/-- Adding any point to a class outside theta produces a unique effective
representative, of degree g. -/
theorem OutsideTheta.add_point {B : Divisor K F} (hB : OutsideTheta B) (P : Place K F) :
    degree (B + Finsupp.single P 1) = genusFF K F ∧ ell (B + Finsupp.single P 1) = 1 := by
  have hd : degree (B + Finsupp.single P 1) = genusFF K F := by
    rw [map_add, hB.1, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one,
      mul_one, sub_add_cancel]
  obtain ⟨W, hw⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  have h := hw (B + Finsupp.single P 1)
  rw [hd] at h
  have hb := ell_le_ell_sub_single_add_deg (B + Finsupp.single P 1) P
  rw [add_sub_cancel_right, hB.2, IsCurveOver.deg_eq_one_of_isAlgClosed] at hb
  exact ⟨hd, by omega⟩

/-- Residuation with respect to the canonical class preserves the
complement of theta. -/
theorem OutsideTheta.canonical_sub (p : Place K F) {B W : Divisor K F}
    (hB : OutsideTheta B) (hw : IsCanonicalClass W) : OutsideTheta (W - B) := by
  have h := hw.riemannRoch p B
  rw [hB.1, hB.2] at h
  refine ⟨?_, by omega⟩
  rw [map_sub, hw.1, hB.1]
  omega

/-- For a base-point-free pencil of degree g+1 and a class outside theta,
every pair in the fiber already belongs to the two regular theta loci. -/
theorem mem_thetaFiber_iff_regular {A B : Divisor K F}
    (hd : A.degree = (genusFF K F : ℤ) + 1) (hA : IsBasePointFreePencil A)
    (hB : OutsideTheta B) (P Q : Place K F) :
    (P, Q) ∈ thetaFiber A B ↔
      IsThetaStar (A - Finsupp.single P 1 - Finsupp.single Q 1) ∧
      IsThetaStar (B - Finsupp.single P 1 + Finsupp.single Q 1) := by
  have hp : degree (A - Finsupp.single P 1) = genusFF K F := by
    rw [map_sub, hd, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one,
      mul_one, add_sub_cancel_right]
  obtain ⟨hq, hq'⟩ := hB.add_point Q
  have hswap : B - Finsupp.single P 1 + Finsupp.single Q 1 =
      B + Finsupp.single Q 1 - Finsupp.single P 1 := by abel
  change (0 < ell (A - Finsupp.single P 1 - Finsupp.single Q 1) ∧
    0 < ell (B - Finsupp.single P 1 + Finsupp.single Q 1)) ↔ _
  rw [hswap, isThetaStar_sub_point_iff hp (hA.2 P), isThetaStar_sub_point_iff hq hq']

/-- Switching the two point projections replaces the second theta
parameter by its canonical complement. -/
theorem mem_thetaFiber_swap_iff {A B W : Divisor K F} (hw : IsCanonicalClass W)
    (hb : B.degree = (genusFF K F : ℤ) - 1) (P Q : Place K F) :
    (Q, P) ∈ thetaFiber A (W - B) ↔ (P, Q) ∈ thetaFiber A B := by
  have h := hw.riemannRoch P (B - Finsupp.single P 1 + Finsupp.single Q 1)
  have he : W - (B - Finsupp.single P 1 + Finsupp.single Q 1) =
      W - B - Finsupp.single Q 1 + Finsupp.single P 1 := by abel
  rw [he, map_add, map_sub, degree_single, degree_single, hb,
    IsCurveOver.deg_eq_one_of_isAlgClosed P, IsCurveOver.deg_eq_one_of_isAlgClosed Q] at h
  change (0 < ell (A - Finsupp.single Q 1 - Finsupp.single P 1) ∧
    0 < ell (W - B - Finsupp.single Q 1 + Finsupp.single P 1)) ↔
      (0 < ell (A - Finsupp.single P 1 - Finsupp.single Q 1) ∧
        0 < ell (B - Finsupp.single P 1 + Finsupp.single Q 1))
  rw [sub_right_comm A]
  omega

end AlgebraicCurve.Divisor
