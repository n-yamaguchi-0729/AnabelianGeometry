/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaGenericTuple
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaIntersection
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionZeroDivisor

/-! # A canonical pencil with a reduced prescribed part -/

public section

namespace AlgebraicCurve.Divisor

open Constructible Filter ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] {A B W : Divisor K F}

/-- One may impose g minus two distinct point conditions on the canonical
system, obtaining a complete pencil. The prescribed part is zero in genus two. -/
theorem exists_reduced_canonical_pencil (p : Place K F) (hg : 2 ≤ genusFF K F)
    (hw : IsCanonicalClass W) :
    ∃ E : Divisor K F, 0 ≤ E ∧ (∀ v, E v ≤ 1) ∧
      E.degree = (genusFF K F : ℤ) - 2 ∧ ell (W - E) = 2 := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places p
  obtain ⟨t, ht, hi⟩ := ((eventually_ell_sub_tuple p W (genusFF K F - 2)
    (by rw [hw.2]; exact Nat.sub_le _ _)).and (eventually_tuple_injective _)).exists
  refine ⟨tupleDivisor t, tupleDivisor_nonneg t, (tupleDivisor_le_one_iff t).mpr hi, ?_, ?_⟩
  · exact (degree_sum_geometric_points t).trans (by omega)
  · rw [ht, hw.2]
    omega

/-- Outside finitely many members of a fixed complete system, some point
of the member lies outside the support of any prescribed effective divisor. -/
theorem eventually_member_new_point (A : Divisor K F) (hb : 0 ≤ B) :
    ∀ᶠ D in cofinite, D ∈ completeLinearSystem A → ∃ S : Place K F, 0 < D S ∧ B S = 0 := by
  classical
  let H := A.degree.toNat • B
  filter_upwards [(Set.finite_Icc 0 H).eventually_cofinite_notMem] with D hD hd
  by_contra h
  apply hD
  refine ⟨hd.1, fun S => ?_⟩
  have hb' : 0 ≤ B S := hb S
  unfold H
  rw [_root_.smul_apply, nsmul_eq_mul]
  by_cases hs : 0 < D S
  · have hne : B S ≠ 0 := fun he => h ⟨S, hs, he⟩
    have hle := coeff_le_degree_of_effective hd.1 S
    rw [degree_of_mem_completeLinearSystem hd] at hle
    have h₀ : (0 : ℤ) ≤ A.degree.toNat := Int.natCast_nonneg _
    calc
      _ ≤ (A.degree.toNat : ℤ) := by omega
      _ = (A.degree.toNat : ℤ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) h₀
  · exact (not_lt.mp hs).trans (mul_nonneg (Int.natCast_nonneg _) hb')

/-- At a point missed by one member of a pencil, only one member
can vanish. -/
theorem eventually_pencil_member_avoids (hA : ell A = 2)
    (hb : B ∈ completeLinearSystem A) {P : Place K F} (hp : B P = 0) :
    ∀ᶠ D in cofinite, D ∈ completeLinearSystem A → D P = 0 := by
  have h₁ := ell_sub_point_lt_of_avoids P hb hp
  have h₂ := ell_le_ell_sub_single_add_deg A P
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed] at h₂
  obtain ⟨E, -, he⟩ :=
    (ell_sub_eq_one_iff_unique_containing P A (Finsupp.single P 1)
      (Finsupp.single_nonneg.mpr zero_le_one)).mp (by omega)
  filter_upwards [eventually_cofinite_ne E] with D hD hd
  by_contra hn
  have hs : 0 ≤ D P := hd.1 P
  exact hD (he D ⟨hd, sub_nonneg.mp (effective_sub_point hd.1 P (by omega))⟩)

end AlgebraicCurve.Divisor
