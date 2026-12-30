/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaIntersection

/-! # The exact dimension defect at a point of a theta fiber -/

public section

namespace AlgebraicCurve.Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Simultaneous vanishing is measured by the pointwise maximum of the
two imposed divisors. -/
theorem lSpace_sub_sup (A X Y : Divisor K F) :
    LSpace (A - (X ⊔ Y)) = LSpace (A - X) ⊓ LSpace (A - Y) := by
  refine le_antisymm (le_inf (lSpace_mono (sub_le_sub_left le_sup_left _))
    (lSpace_mono (sub_le_sub_left le_sup_right _))) ?_
  intro f hf
  by_cases hz : f = 0
  · rw [hz]
    exact Submodule.zero_mem _
  refine mem_lSpace_iff_ord.mpr (.inr ?_)
  intro v
  have hx := (mem_lSpace_iff_ord.mp hf.1).resolve_left hz v
  have hy := (mem_lSpace_iff_ord.mp hf.2).resolve_left hz v
  rw [sub_apply] at hx hy
  rw [sub_apply, Finsupp.sup_apply]
  omega

/-- The extra point does not affect the common part when the second
divisor misses it. -/
private theorem sup_add_point_eq (X Y : Divisor K F) (hx : 0 ≤ X)
    (P : Place K F) (hp : Y P = 0) :
    (X + Finsupp.single P 1) ⊔ Y = X + Finsupp.single P 1 + Y - (X ⊓ Y) := by
  apply Finsupp.ext
  intro v
  simp only [Finsupp.sup_apply, Finsupp.inf_apply,
    add_apply, sub_apply]
  by_cases h : v = P
  · subst v
    have ht : 0 ≤ X P := hx P
    rw [Finsupp.single_eq_same, hp]
    omega
  · rw [Finsupp.single_eq_of_ne h]
    omega

variable [IsAlgClosed K] [IsCurveOver K F]

private theorem ell_eq_one_of_nonneg_le (P : Place K F) {X Y : Divisor K F}
    (hx : 0 ≤ X) (hxy : X ≤ Y) (hy : ell Y = 1) : ell X = 1 := by
  have : Module.Finite K (LSpace Y) := Module.finite_of_finrank_pos
    (show 0 < ell Y by rw [hy]; exact Nat.one_pos)
  have hle : ell X ≤ ell Y := Submodule.finrank_mono (lSpace_mono hxy)
  have hpos : 0 < ell X := by
    refine (ell_pos_iff_completeLinearSystem_nonempty P _).mpr ⟨X, hx, ?_⟩
    rw [sub_self]
    exact mem_principal.mp (AddSubgroup.zero_mem _)
  omega

variable [Algebra.EssFiniteType K F]

/-- The dimension of the intersection of the two vanishing subspaces is
exactly the degree of the common divisor, counting multiplicities. -/
theorem ell_theta_intersection {A B W X Y : Divisor K F}
    (hw : IsCanonicalClass W) (hd : A.degree = (genusFF K F : ℤ) + 1)
    (hb : OutsideTheta B) (P : Place K F)
    (hx : X ∈ completeLinearSystem (A - Finsupp.single P 1))
    (hy : Y ∈ completeLinearSystem (W - B + Finsupp.single P 1)) (hp : Y P = 0) :
    (ell (W + A - ((X + Finsupp.single P 1) ⊔ Y)) : ℤ) = degree (X ⊓ Y) := by
  have hc := (hb.canonical_sub P hw).add_point P
  have hdy : Y.degree = genusFF K F := (degree_of_mem_completeLinearSystem hy).trans hc.1
  have hey : ell Y = 1 := (ell_eq_of_isPrincipal_sub hy.2).trans hc.2
  have hxe : (X + Finsupp.single P 1) ∈ completeLinearSystem A :=
    (add_mem_completeLinearSystem_of_sub (Finsupp.single_nonneg.mpr zero_le_one) hx).1
  have hdx := degree_of_mem_completeLinearSystem hxe
  have hz : ell (Y - (X ⊓ Y)) = 1 :=
    ell_eq_one_of_nonneg_le P (sub_nonneg.mpr inf_le_right)
      (sub_le_self _ (le_inf hx.1 hy.1)) hey
  let U : Divisor K F := (X + Finsupp.single P 1) ⊔ Y
  have hU : U = X + Finsupp.single P 1 + Y - (X ⊓ Y) :=
    sup_add_point_eq X Y hx.1 P hp
  have hu : IsPrincipal (W - (W + A - U) - (Y - (X ⊓ Y))) := by
    rw [hU, show W - (W + A - (X + Finsupp.single P 1 + Y - (X ⊓ Y))) - (Y - (X ⊓ Y)) =
      X + Finsupp.single P 1 - A by abel]
    exact hxe.2
  have hdU : U.degree = A.degree + Y.degree - degree (X ⊓ Y) := by
    rw [hU, map_sub, map_add, hdx]
  have h := hw.riemannRoch P (W + A - U)
  rw [ell_eq_of_isPrincipal_sub hu, hz, map_sub, map_add, hdU, hdy, hw.1, hd] at h
  change (ell (W + A - U) : ℤ) = degree (X ⊓ Y)
  omega

/-- At each P, the common zeros are precisely the visible partners of P.
The same common divisor measures the rank defect of the two subspaces. -/
theorem exists_thetaFiber_subspaces {A B W : Divisor K F}
    (hd : A.degree = (genusFF K F : ℤ) + 1) (hA : IsBasePointFreePencil A)
    (hb : OutsideTheta B) (hw : IsCanonicalClass W) (P : Place K F) :
    ∃ X Y : Divisor K F, X ∈ completeLinearSystem (A - Finsupp.single P 1) ∧
      Y ∈ completeLinearSystem (W - B + Finsupp.single P 1) ∧
      (∀ Q, (P, Q) ∈ thetaFiber A B ↔ Q ∈ (X ⊓ Y).support) ∧
      (Module.finrank K ↥(LSpace (W + A - (X + Finsupp.single P 1)) ⊓
        LSpace (W + A - Y)) : ℤ) = degree (X ⊓ Y) := by
  obtain ⟨X, Y, hx, hy, -, -, hp, h⟩ := exists_thetaFiber_residual_intersection hd hA hb hw P
  refine ⟨X, Y, hx, hy, ?_, ?_⟩
  · intro Q
    have hx' : 0 ≤ X Q := hx.1 Q
    have hy' : 0 ≤ Y Q := hy.1 Q
    rw [h, Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
      Finsupp.inf_apply]
    omega
  · rw [← lSpace_sub_sup]
    exact ell_theta_intersection hw hd hb P hx hy hp

end AlgebraicCurve.Divisor
