/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaRank

/-! # Two multiplication maps detecting the partners of a point in a theta fiber -/

public section

namespace AlgebraicCurve.Divisor

open AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Ell_add_of_forall_eq_ord

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A representative X of D supplies a section with zero divisor X. -/
theorem exists_section_of_mem_completeLinearSystem {D X : Divisor K F}
    (h : X ∈ completeLinearSystem D) :
    ∃ f : F, f ≠ 0 ∧ f ∈ LSpace D ∧ ∀ v, (X - D) v = v.ord f := by
  obtain ⟨f, hf, he⟩ := h.2
  refine ⟨f, hf, mem_lSpace_iff_ord.mpr (.inr ?_), he⟩
  intro v
  rw [← he, sub_apply]
  have hv : 0 ≤ X v := h.1 v
  omega

/-- Multiplication by the prescribed section identifies the image
exactly with the space vanishing on its zero divisor. -/
theorem lSpace_map_mulLeft_of_difference {B D : Divisor K F} {f : F} (hf : f ≠ 0)
    (h : ∀ v, (B - D) v = v.ord f) :
    (LSpace B).map (LinearMap.mulLeft K f) = LSpace D := by
  have ht := RRSol.lSpace_add_map_mulLeft (D := D) hf h
  rw [show D + (B - D) = B by abel] at ht
  exact ht

variable [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- The two component maps have the same source and target dimensions.
Their combined image has codimension equal to the degree of the common
divisor of the two residual systems. -/
theorem thetaFiber_subspace_dimensions {A B W X Y : Divisor K F}
    (hd : A.degree = (genusFF K F : ℤ) + 1) (hb : OutsideTheta B) (hw : IsCanonicalClass W)
    (P : Place K F) (hx : X ∈ completeLinearSystem (A - Finsupp.single P 1))
    (hy : Y ∈ completeLinearSystem (W - B + Finsupp.single P 1)) (hp : Y P = 0) :
    let U := LSpace (W + A - (X + Finsupp.single P 1))
    let V := LSpace (W + A - Y)
    U ⊔ V ≤ LSpace (W + A) ∧ ell (W + A) = 2 * genusFF K F ∧
      Module.finrank K U = genusFF K F ∧ Module.finrank K V = genusFF K F ∧
      (Module.finrank K ↥(U ⊔ V) : ℤ) + degree (X ⊓ Y) = 2 * (genusFF K F : ℤ) := by
  intro U V
  have hc := constantsAreBase_of_deg_eq_one P (IsCurveOver.deg_eq_one_of_isAlgClosed P)
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := by
    rw [hc]
    infer_instance
  have : FiniteDimensional K U := finiteDimensional_lSpace _
  have : FiniteDimensional K V := finiteDimensional_lSpace _
  have hxe : X + Finsupp.single P 1 ∈ completeLinearSystem A :=
    (add_mem_completeLinearSystem_of_sub (Finsupp.single_nonneg.mpr zero_le_one) hx).1
  have hdy := (degree_of_mem_completeLinearSystem hy).trans ((hb.canonical_sub P hw).add_point P).1
  have hdeg : degree (W + A) = 3 * (genusFF K F : ℤ) - 1 := by
    rw [map_add, hw.1, hd]
    omega
  have ht : ell (W + A) = 2 * genusFF K F := by
    have h := ell_of_canonical_formula (hw.riemannRoch P) (W + A) (by omega)
    omega
  have hu : Module.finrank K U = genusFF K F := by
    have hpr : IsPrincipal (W - (W + A - (X + Finsupp.single P 1))) := by
      rw [show W - (W + A - (X + Finsupp.single P 1)) = X + Finsupp.single P 1 - A by abel]
      exact hxe.2
    exact (ell_eq_of_isPrincipal_sub hpr).symm.trans hw.2
  have hv : Module.finrank K V = genusFF K F := by
    have hdeg' : degree (W + A - Y) = 2 * (genusFF K F : ℤ) - 1 := by
      rw [map_sub, hdeg, hdy]
      omega
    have h := ell_of_canonical_formula (hw.riemannRoch P) (W + A - Y) hdeg'.ge
    change ell (W + A - Y) = genusFF K F
    omega
  have hi : (Module.finrank K ↥(U ⊓ V) : ℤ) = degree (X ⊓ Y) := by
    unfold U V
    rw [← lSpace_sub_sup]
    exact ell_theta_intersection hw hd hb P hx hy hp
  refine ⟨sup_le (lSpace_mono (sub_le_self _ hxe.1)) (lSpace_mono (sub_le_self _ hy.1)),
    ht, hu, hv, ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

/-- At any point there are two explicit nonzero sections whose multiplication
maps detect the exact incidence condition on the second point. -/
theorem exists_thetaFiber_multiplication {A B W : Divisor K F}
    (hd : A.degree = (genusFF K F : ℤ) + 1) (hA : IsBasePointFreePencil A)
    (hb : OutsideTheta B) (hw : IsCanonicalClass W) (P : Place K F) :
    ∃ a s : F, a ≠ 0 ∧ s ≠ 0 ∧ a ∈ LSpace (A - Finsupp.single P 1) ∧
      s ∈ LSpace (W - B + Finsupp.single P 1) ∧
      let U := (LSpace W).map (LinearMap.mulLeft K a)
      let V := (LSpace (A + B - Finsupp.single P 1)).map (LinearMap.mulLeft K s)
      U ⊔ V ≤ LSpace (W + A) ∧ ell (W + A) = 2 * genusFF K F ∧
        Module.finrank K U = genusFF K F ∧ Module.finrank K V = genusFF K F ∧
        (U ⊔ V = LSpace (W + A) ↔ ∀ Q, (P, Q) ∉ thetaFiber A B) := by
  obtain ⟨X, Y, hx, hy, -, -, hp, h⟩ := exists_thetaFiber_residual_intersection hd hA hb hw P
  obtain ⟨a, ha, ha', hae⟩ := exists_section_of_mem_completeLinearSystem hx
  obtain ⟨s, hs, hs', hse⟩ := exists_section_of_mem_completeLinearSystem hy
  have hua := lSpace_map_mulLeft_of_difference (B := W)
    (D := W + A - (X + Finsupp.single P 1)) ha (by
      rw [show W - (W + A - (X + Finsupp.single P 1)) = X - (A - Finsupp.single P 1) by abel]
      exact hae)
  have hvs := lSpace_map_mulLeft_of_difference (B := A + B - Finsupp.single P 1)
    (D := W + A - Y) hs (by
      rw [show A + B - Finsupp.single P 1 - (W + A - Y) = Y - (W - B + Finsupp.single P 1)
        by abel]
      exact hse)
  refine ⟨a, s, ha, hs, ha', hs', ?_⟩
  rw [hua, hvs]
  obtain ⟨hle, ht, hu, hv, hd'⟩ := thetaFiber_subspace_dimensions hd hb hw P hx hy hp
  refine ⟨hle, ht, hu, hv, ?_⟩
  have hn : 0 ≤ X ⊓ Y := le_inf hx.1 hy.1
  have hz : degree (X ⊓ Y) = 0 ↔ ∀ Q, (P, Q) ∉ thetaFiber A B := by
    constructor
    · intro he Q hq
      have his := congrArg (fun D : Divisor K F => D Q) (effective_zero hn he)
      change (X ⊓ Y) Q = 0 at his
      rw [Finsupp.inf_apply] at his
      obtain ⟨hx', hy'⟩ := (h Q).mp hq
      have h₁ := Finsupp.mem_support_iff.mp hx'
      have h₂ := Finsupp.mem_support_iff.mp hy'
      omega
    · intro he
      have heq : X ⊓ Y = 0 := by
        apply Finsupp.ext
        intro Q
        have hx' : 0 ≤ X Q := hx.1 Q
        have hy' : 0 ≤ Y Q := hy.1 Q
        have hm := he Q
        rw [h, Finsupp.mem_support_iff, Finsupp.mem_support_iff] at hm
        rw [Finsupp.inf_apply, zero_apply]
        omega
      rw [heq, map_zero]
  rw [← hz]
  constructor
  · intro heq
    rw [heq] at hd'
    unfold ell at ht
    omega
  · intro he
    have hc := constantsAreBase_of_deg_eq_one P (IsCurveOver.deg_eq_one_of_isAlgClosed P)
    have : FiniteDimensional K (LSpace (0 : Divisor K F)) := by
      rw [hc]
      infer_instance
    have : FiniteDimensional K (LSpace (W + A)) := finiteDimensional_lSpace _
    apply Submodule.eq_of_le_of_finrank_eq hle
    unfold ell at ht
    omega

end AlgebraicCurve.Divisor
