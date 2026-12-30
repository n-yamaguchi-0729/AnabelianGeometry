/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaGauss
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelIndependentPoints
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelUniqueSystem

/-! # Moving regular theta classes by a single point difference -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

private theorem avoids_regular_translate (R : Place K F) {X : Divisor K F}
    (hx : IsThetaStar X) :
    ∃ S : Set (Place K F), S.Finite ∧
      ∀ P Q : Place K F, P ≠ Q → P ∉ S → Q ∉ S → ell (X + (pt[P] - pt[Q])) = 0 := by
  obtain ⟨W, hw⟩ := exists_isCanonicalClass R
  have hy := hx.canonical_sub R hw
  obtain ⟨E, he, -⟩ := (ell_eq_one_iff_unique_representative R _).mp hx.2
  obtain ⟨B, hb, -⟩ := (ell_eq_one_iff_unique_representative R _).mp hy.2
  refine ⟨_, B.support.finite_toSet.union E.support.finite_toSet, ?_⟩
  intro P Q hpq hp hq
  have hP : B P = 0 := Finsupp.notMem_support_iff.mp (fun h => hp (.inl h))
  have hQ : E Q = 0 := Finsupp.notMem_support_iff.mp (fun h => hq (.inr h))
  have h₁ := ell_sub_point_lt_of_avoids P hb hP
  have h₂ := hw.riemannRoch R (X + pt[P])
  rw [← sub_sub, map_add, hx.1, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
    Nat.cast_one, mul_one] at h₂
  rw [hy.2] at h₁
  have he' : E + pt[P] ∈ completeLinearSystem (X + pt[P]) := by
    exact ⟨add_nonneg he.1 (Finsupp.single_nonneg.mpr zero_le_one),
      by rw [add_sub_add_right_eq_sub]; exact he.2⟩
  have h₃ := ell_sub_point_lt_of_avoids Q he' (by
    rw [add_apply, hQ, Finsupp.single_eq_of_ne hpq.symm, zero_add])
  rw [← add_sub_assoc]
  omega

/-- Outside one finite set, any ordered pair of distinct places moves
all members of a finite family of regular classes outside theta. -/
theorem exists_finite_regular_exceptions (R : Place K F) {I : Type*} [Finite I]
    {X : I → Divisor K F} (hx : ∀ j, IsThetaStar (X j)) :
    ∃ S : Set (Place K F), S.Finite ∧ ∀ P Q : Place K F,
      P ≠ Q → P ∉ S → Q ∉ S → ∀ j, ell (X j + (pt[P] - pt[Q])) = 0 := by
  choose S hs he using fun j => avoids_regular_translate R (hx j)
  exact ⟨_, Set.finite_iUnion hs, fun P Q hpq hp hq j =>
    he j P Q hpq (fun h => hp (Set.mem_iUnion.mpr ⟨j, h⟩))
      (fun h => hq (Set.mem_iUnion.mpr ⟨j, h⟩))⟩

end AlgebraicCurve.Divisor.ThetaCycle
