/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CanonicalPencilBase
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGaussTransport

/-! # Reduced theta representatives in one complete canonical pencil -/

public section

namespace AlgebraicCurve.Divisor

open Filter ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {W E B D : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

private theorem reducedStar_add_moving_point (hw : IsCanonicalClass W)
    (he : 0 ≤ E) (hred : ∀ v, E v ≤ 1) (hd : E.degree = (genusFF K F : ℤ) - 2)
    (ha : ell (W - E) = 2) (hb : B ∈ completeLinearSystem (W - E))
    {S : Place K F} (hbS : B S = 0) (heS : E S = 0) :
    ReducedStar (E + pt[S]) := by
  have h₁ := ell_sub_point_lt_of_avoids S hb hbS
  have h₂ := ell_le_ell_sub_single_add_deg (W - E) S
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed] at h₂
  have hdeg : degree (E + pt[S]) = (genusFF K F : ℤ) - 1 := by
    rw [map_add, hd, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      Nat.cast_one, mul_one]
    omega
  have hr := hw.riemannRoch S (E + pt[S])
  rw [← sub_sub, hdeg] at hr
  have ht : IsThetaStar (E + pt[S]) := ⟨hdeg, by omega⟩
  have hm : E + pt[S] ∈ completeLinearSystem (E + pt[S]) :=
    mem_own_completeLinearSystem (add_nonneg he (Finsupp.single_nonneg.mpr zero_le_one))
  refine (reducedStar_iff_coeff_le_one ht hm).mpr fun v => ?_
  rw [add_apply]
  by_cases hv : v = S
  · subst v
    rw [heS, Finsupp.single_eq_same, zero_add]
  · rw [Finsupp.single_eq_of_ne hv, add_zero]
    exact hred v

/-- In a complete pencil obtained by imposing g minus two distinct
independent points, every member outside a finite set is a Gauss section
for a reduced regular theta class. No reducedness of the entire canonical
zero divisor is required. -/
theorem eventually_canonical_member_reduced_gauss (hw : IsCanonicalClass W)
    (he : 0 ≤ E) (hred : ∀ v, E v ≤ 1) (hd : E.degree = (genusFF K F : ℤ) - 2)
    (ha : ell (W - E) = 2) (hb : B ∈ completeLinearSystem (W - E)) :
    ∀ᶠ D in cofinite, D ∈ completeLinearSystem (W - E) →
      ∃ (X : Divisor K F) (α : LSpace W), ReducedStar X ∧ IsGaussSection X α ∧
        D + E = divOf α.val + W := by
  filter_upwards [eventually_member_new_point (W - E) (add_nonneg hb.1 he)] with D hD hm
  obtain ⟨S, hs, h⟩ := hD hm
  have h₁ : 0 ≤ B S := hb.1 S
  have h₂ : 0 ≤ E S := he S
  rw [add_apply] at h
  have hX := reducedStar_add_moving_point hw he hred hd ha hb (S := S) (by omega) (by omega)
  have hDE := (add_mem_completeLinearSystem_of_sub he hm).1
  obtain ⟨a, hn, ha', hv⟩ := exists_section_of_mem_completeLinearSystem hDE
  have hα : D + E = divOf a + W := by
    apply sub_eq_iff_eq_add.mp
    ext v
    rw [divOf_coeff, hv]
  refine ⟨E + pt[S], ⟨a, ha'⟩, hX, ?_, hα⟩
  have hself : E + pt[S] ∈ completeLinearSystem (E + pt[S]) :=
    mem_own_completeLinearSystem (add_nonneg he (Finsupp.single_nonneg.mpr zero_le_one))
  refine isGaussSection_of_le hn hself ?_
  change E + pt[S] ≤ divOf a + W
  rw [← hα, add_comm E]
  exact add_le_add (sub_nonneg.mp (effective_sub_point hm.1 S (by omega))) le_rfl

end AlgebraicCurve.Divisor
