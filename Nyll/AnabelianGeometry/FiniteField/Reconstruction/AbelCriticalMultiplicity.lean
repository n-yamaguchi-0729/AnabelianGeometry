/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalEquation
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaProductRank

/-! # A repeated common zero forces the critical equation -/

public section

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {A B W D X Y : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- Every regular theta class has a representative of its Gauss line
in the chosen canonical system. -/
theorem IsThetaStar.exists_gaussSection (P : Place K F) (hd : IsThetaStar D)
    (hw : IsCanonicalClass W) : ∃ α : LSpace W, IsGaussSection D α := by
  obtain ⟨X, hx, -⟩ := (ell_eq_one_iff_unique_representative P D).mp hd.2
  obtain ⟨Y, hy, -⟩ := (ell_eq_one_iff_unique_representative P _).mp
    (hd.canonical_sub P hw).2
  obtain ⟨x, hn, hmx, -⟩ := exists_section_of_mem_completeLinearSystem hx
  obtain ⟨y, hn', hmy, -⟩ := exists_section_of_mem_completeLinearSystem hy
  have hm := mul_mem_lSpace_add hmx hmy
  rw [add_comm D, sub_add_cancel] at hm
  exact ⟨⟨x * y, hm⟩, mul_ne_zero hn hn', x, hmx, y, hmy, rfl⟩

namespace Theta

private theorem gauss_zero_of_double (Q : Place K F)
    (hw : IsCanonicalClass W) (hd : IsThetaStar (D - pt[Q]))
    (hx : X ∈ completeLinearSystem D) (hq : 2 ≤ X Q) {α : LSpace W}
    (hα : IsGaussSection (D - pt[Q]) α) : evalAtPoint W Q α = 0 := by
  obtain ⟨E, he, hg⟩ := hα.incidence Q hw hd
  have hle : pt[Q] ≤ X := by
    intro R
    by_cases h : R = Q
    · subst R
      rw [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne h]
      exact hx.1 R
  have hx' : X - pt[Q] ∈ completeLinearSystem (D - pt[Q]) :=
    (sub_mem_completeLinearSystem_iff D pt[Q] X
      (Finsupp.single_nonneg.mpr zero_le_one)).mpr ⟨hx, hle⟩
  have heq := ((ell_eq_one_iff_unique_representative Q _).mp hd.2).unique he hx'
  have h' := hg.2.2.2 Q
  rw [heq, sub_apply, Finsupp.single_eq_same, add_apply, divOf_coeff] at h'
  apply (evalAtPoint_zero_iff Q α).mpr
  refine mem_lSpace_iff_ord.mpr (.inr ?_)
  intro R
  rw [sub_apply]
  by_cases h : R = Q
  · subst R
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne h, sub_zero]
    exact (mem_lSpace_iff_ord.mp α.property).resolve_left hα.1 R

/-- If the two residual divisors have a multiple common zero, both
Gauss representatives vanish there and the critical equation holds. -/
theorem critical_of_common_double (hd : A.degree = (genusFF K F : ℤ) + 1)
    (hA : IsBasePointFreePencil A) (hb : OutsideTheta B) (hw : IsCanonicalClass W)
    {P Q : Place K F} (h : (P, Q) ∈ thetaFiber A B)
    (hx : X ∈ completeLinearSystem (A - pt[P]))
    (hy : Y ∈ completeLinearSystem (W - B + pt[P]))
    (hq : 2 ≤ (X ⊓ Y) Q) : IsCriticalPair A B W P Q := by
  rw [Finsupp.inf_apply] at hq
  obtain ⟨hX, hY⟩ := (mem_thetaFiber_iff_regular hd hA hb P Q).mp h
  obtain ⟨α, hα⟩ := hX.exists_gaussSection P hw
  obtain ⟨β, hβ⟩ := hY.exists_gaussSection P hw
  have ha := gauss_zero_of_double Q hw hX hx (by omega) hα
  have hY' := hY.canonical_sub P hw
  have hβ' := hβ.canonical_sub
  rw [show W - (B - pt[P] + pt[Q]) = W - B + pt[P] - pt[Q] by abel] at hY' hβ'
  have hb' := gauss_zero_of_double Q hw hY' hy (by omega) hβ'
  exact ⟨α, β, hα, hβ, by rw [ha, hb', mul_zero, zero_mul, add_zero]⟩

/-- In the absence of a critical pair over P, the defect counts the
distinct partners exactly. -/
theorem product_rank_of_noncritical (hd : A.degree = (genusFF K F : ℤ) + 1)
    (hA : IsBasePointFreePencil A) (hb : OutsideTheta B) (hw : IsCanonicalClass W)
    (P : Place K F) (h : ∀ Q, (P, Q) ∈ thetaFiber A B → ¬IsCriticalPair A B W P Q)
    {a s : F} (ha : a ≠ 0) (hs : s ≠ 0)
    (ha' : a ∈ LSpace (A - pt[P])) (hs' : s ∈ LSpace (W - B + pt[P])) :
    Module.finrank K ↥((LSpace W).map (LinearMap.mulLeft K a) ⊔
      (LSpace (A + B)).map (LinearMap.mulLeft K s)) + {Q | (P, Q) ∈ thetaFiber A B}.ncard =
      2 * genusFF K F + 1 := by
  obtain ⟨X, Y, hx, hy, -, -, hp, hmem⟩ := exists_thetaFiber_residual_intersection hd hA hb hw P
  have he : {Q | (P, Q) ∈ thetaFiber A B} = (↑(X ⊓ Y).support : Set (Place K F)) := by
    apply Set.ext
    intro Q
    have hx' : 0 ≤ X Q := hx.1 Q
    have hy' : 0 ≤ Y Q := hy.1 Q
    change (P, Q) ∈ thetaFiber A B ↔ Q ∈ (X ⊓ Y).support
    rw [hmem, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
      Finsupp.mem_support_iff, Finsupp.inf_apply]
    omega
  have hc : degree (X ⊓ Y) = ((X ⊓ Y).support.card : ℤ) := by
    rw [degree_eq_sum]
    calc
      _ = ∑ _Q ∈ (X ⊓ Y).support, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro Q hQ
        have hn : 0 ≤ (X ⊓ Y) Q := (show 0 ≤ X ⊓ Y from le_inf hx.1 hy.1) Q
        have hne := Finsupp.mem_support_iff.mp hQ
        have hm : (P, Q) ∈ thetaFiber A B := (Set.ext_iff.mp he Q).mpr hQ
        have hlt : ¬ 2 ≤ (X ⊓ Y) Q :=
          fun hz => h Q hm (critical_of_common_double hd hA hb hw hm hx hy hz)
        rw [IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
        omega
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hr := product_rank_of_members hd hA hb hw P ha hs ha' hs' hx hy hp
  rw [hc] at hr
  rw [he, Set.ncard_coe_finset]
  omega

end Theta

end AlgebraicCurve.Divisor
