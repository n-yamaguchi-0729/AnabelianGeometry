/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaMultiplication

/-! # Product rank with an additional pole in the second image -/

public section

namespace AlgebraicCurve.Divisor.Theta

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

private theorem sup_sub_point_eq {X Y : Divisor K F} (hx : 0 ≤ X)
    (P : Place K F) (hp : Y P = 0) : (X + pt[P]) ⊔ (Y - pt[P]) = (X + pt[P]) ⊔ Y := by
  apply Finsupp.ext
  intro Q
  rw [Finsupp.sup_apply, Finsupp.sup_apply, sub_apply]
  by_cases he : Q = P
  · subst Q
    have hn : 0 ≤ X P := hx P
    rw [Finsupp.single_eq_same, hp, add_apply, Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne he, sub_zero]

variable [IsAlgClosed K] [IsCurveOver K F]

private theorem section_orders (P : Place K F) {D X : Divisor K F}
    (hd : ell D = 1) (hx : X ∈ completeLinearSystem D) {f : F} (hf : f ≠ 0)
    (hm : f ∈ LSpace D) : ∀ v, (X - D) v = v.ord f := by
  have h : divOf f + D ∈ completeLinearSystem D := by
    constructor
    · intro v
      rw [zero_apply, add_apply, divOf_coeff]
      have hv := (mem_lSpace_iff_ord.mp hm).resolve_left hf v
      omega
    · rw [add_sub_cancel_right]
      exact mem_principal.mp (divOf_mem_principal hf)
  have he := ((ell_eq_one_iff_unique_representative P D).mp hd).unique hx h
  intro v
  rw [he, add_sub_cancel_right, divOf_coeff]

variable [Algebra.EssFiniteType K F] {A B W : Divisor K F}

/-- The number of sections in the right column block. -/
theorem ell_add (P : Place K F) (hd : A.degree = (genusFF K F : ℤ) + 1)
    (hb : OutsideTheta B) (hw : IsCanonicalClass W) :
    ell (A + B) = genusFF K F + 1 := by
  have hdeg : degree (A + B) = 2 * (genusFF K F : ℤ) := by
    rw [map_add, hd, hb.1]
    omega
  have h := ell_of_canonical_formula (hw.riemannRoch P) (A + B) (by omega)
  omega

/-- The exact defect for any chosen representatives of the two residual
systems is the degree of their common part. -/
theorem product_rank_of_members (hd : A.degree = (genusFF K F : ℤ) + 1)
    (hA : IsBasePointFreePencil A) (hb : OutsideTheta B) (hw : IsCanonicalClass W)
    (P : Place K F) {a s : F} (ha : a ≠ 0) (hs : s ≠ 0)
    (ha' : a ∈ LSpace (A - pt[P])) (hs' : s ∈ LSpace (W - B + pt[P]))
    {X Y : Divisor K F} (hx : X ∈ completeLinearSystem (A - pt[P]))
    (hy : Y ∈ completeLinearSystem (W - B + pt[P])) (hp : Y P = 0) :
    (Module.finrank K ↥((LSpace W).map (LinearMap.mulLeft K a) ⊔
      (LSpace (A + B)).map (LinearMap.mulLeft K s)) : ℤ) + degree (X ⊓ Y) =
      2 * (genusFF K F : ℤ) + 1 := by
  have hdy := (degree_of_mem_completeLinearSystem hy).trans ((hb.canonical_sub P hw).add_point P).1
  have hua := lSpace_map_mulLeft_of_difference (B := W)
    (D := W + A - (X + pt[P])) ha (by
      rw [show W - (W + A - (X + pt[P])) = X - (A - pt[P]) by abel]
      exact section_orders P (hA.2 P) hx ha ha')
  have hvs := lSpace_map_mulLeft_of_difference (B := A + B)
    (D := W + A + pt[P] - Y) hs (by
      rw [show A + B - (W + A + pt[P] - Y) = Y - (W - B + pt[P]) by abel]
      exact section_orders P ((hb.canonical_sub P hw).add_point P).2 hy hs hs')
  rw [hua, hvs]
  let U := LSpace (W + A - (X + pt[P]))
  let V := LSpace (W + A + pt[P] - Y)
  have hu : Module.finrank K U = genusFF K F :=
    (thetaFiber_subspace_dimensions hd hb hw P hx hy hp).2.2.1
  have hv : Module.finrank K V = genusFF K F + 1 := by
    have hdv : degree (W + A + pt[P] - Y) = 2 * (genusFF K F : ℤ) := by
      rw [map_sub, map_add, map_add, hw.1, hd, degree_single,
        IsCurveOver.deg_eq_one_of_isAlgClosed, hdy]
      omega
    have ht := ell_of_canonical_formula (hw.riemannRoch P) (W + A + pt[P] - Y) (by omega)
    change ell (W + A + pt[P] - Y) = _
    omega
  have hi : (Module.finrank K ↥(U ⊓ V) : ℤ) = degree (X ⊓ Y) := by
    unfold U V
    rw [show W + A + pt[P] - Y = W + A - (Y - pt[P]) by abel, ← lSpace_sub_sup,
      sup_sub_point_eq hx.1 P hp]
    exact ell_theta_intersection hw hd hb P hx hy hp
  have hc := constantsAreBase_of_deg_eq_one P (IsCurveOver.deg_eq_one_of_isAlgClosed P)
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := by
    rw [hc]
    infer_instance
  have : FiniteDimensional K U := finiteDimensional_lSpace _
  have : FiniteDimensional K V := finiteDimensional_lSpace _
  have hr := Submodule.finrank_sup_add_finrank_inf_eq U V
  change (Module.finrank K ↥(U ⊔ V) : ℤ) + degree (X ⊓ Y) = _
  omega

/-- The product spaces have an effective intersection defect. Its
support is exactly the set of partners of the fixed first point. -/
theorem exists_product_defect (hd : A.degree = (genusFF K F : ℤ) + 1)
    (hA : IsBasePointFreePencil A) (hb : OutsideTheta B) (hw : IsCanonicalClass W)
    (P : Place K F) {a s : F} (ha : a ≠ 0) (hs : s ≠ 0)
    (ha' : a ∈ LSpace (A - pt[P])) (hs' : s ∈ LSpace (W - B + pt[P])) :
    ∃ E : Divisor K F, 0 ≤ E ∧ (∀ Q, (P, Q) ∈ thetaFiber A B ↔ Q ∈ E.support) ∧
      (Module.finrank K ↥((LSpace W).map (LinearMap.mulLeft K a) ⊔
        (LSpace (A + B)).map (LinearMap.mulLeft K s)) : ℤ) + E.degree =
        2 * (genusFF K F : ℤ) + 1 := by
  obtain ⟨X, Y, hx, hy, -, -, hp, h⟩ :=
    exists_thetaFiber_residual_intersection hd hA hb hw P
  refine ⟨X ⊓ Y, le_inf hx.1 hy.1, ?_, ?_⟩
  · intro Q
    have hx' : 0 ≤ X Q := hx.1 Q
    have hy' : 0 ≤ Y Q := hy.1 Q
    rw [h, Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
      Finsupp.inf_apply]
    omega
  exact product_rank_of_members hd hA hb hw P ha hs ha' hs' hx hy hp

end AlgebraicCurve.Divisor.Theta
