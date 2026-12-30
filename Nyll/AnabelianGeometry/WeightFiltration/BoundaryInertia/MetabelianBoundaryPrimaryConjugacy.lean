module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CurveMetabelianBoundaryParameter
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence

/-! # From retained boundary conjugacy to the original primary parameters -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.WeightFiltration

universe u₁ u₂ u₃

attribute [local instance] proCResidualCore_isClosed

/-- A geometric conjugacy of two actual retained elements gives the same
value in the primary geometric map. -/
theorem markedPrimary_apply_of_retained_geometric_conjugate
    {P Q Γ G H : Type*} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    [Group Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (p : P →* Γ) (q : Q →* Γ) (Φ : P ≃ₜ* Q) (hΦ : ∀ x, q (Φ x) = p x)
    (E₁ : MaxSolvQuot G 2 ≃ₜ* p.ker) (E₂ : MaxSolvQuot H 2 ≃ₜ* q.ker)
    (a : MaxSolvQuot G 2) (b : MaxSolvQuot H 2) (d : Q) (hd : q d = 1)
    (h : Φ (E₁ a).val = d * (E₂ b).val * d⁻¹) :
    let D := (E₁.trans (kernelContinuousMulEquiv Φ p q hΦ)).trans E₂.symm
    metabelianInducedAbelianEquiv D (metabelianAbelianProjection G a) =
      metabelianAbelianProjection H b := by
  intro D
  let d' := E₂.symm (⟨d, hd⟩ : q.ker)
  have hd' : (E₂ d').val = d := congrArg Subtype.val (E₂.apply_symm_apply ⟨d, hd⟩)
  have hD : D a = d' * b * (d')⁻¹ := by
    apply E₂.injective
    apply Subtype.ext
    have he : (E₂ (D a)).val = Φ (E₁ a).val :=
      congrArg Subtype.val (E₂.apply_symm_apply (kernelContinuousMulEquiv Φ p q hΦ (E₁ a)))
    refine he.trans (h.trans ?_)
    rw [map_mul, map_mul, map_inv]
    change d * (E₂ b).val * d⁻¹ = (E₂ d').val * (E₂ b).val * ((E₂ d').val)⁻¹
    rw [hd']
  rw [metabelianInducedAbelianEquiv_projection, hD, map_mul, map_mul, map_inv,
    mul_comm (metabelianAbelianProjection H d'), mul_assoc, mul_inv_cancel, mul_one]

/-- At a full roots representative the primary projection of the original
metabelian boundary parameter is the primary image of its original abelian
boundary parameter. -/
theorem curveMetabelianBoundaryParameter_project_quotient_mk
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] (M : CurveModel K F)
    {Y : Scheme} [IsIntegral Y] [CompactSpace Y]
    (j : Y ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F Y.functionField]
    (hfield : algebraMap F Y.functionField = (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra Y.functionField Ω] [Algebra F Ω]
    [IsScalarTower F Y.functionField Ω] [IsSepClosed Ω]
    [IsSepClosure Y.functionField Ω] [IsSepClosure F Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω]
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal]
    (ell : ℕ) [Fact ell.Prime] (v : M.openBoundaryPlaces j) :
    let T := (primeToRootsSystem K K).inverseLimit
    let G := Aut (fiber (Y.genericExtensionMorphism Ω))
    let p := ContinuousMonoidHom.quotientMk (proCResidualCore (FiniteGroupClass.pGroup ell) G)
    let : Finite (M.openBoundaryPlaces j) := M.openBoundaryPlaces_finite j
    ∀ a : T,
      metabelianAbelianProjection _
          ((curveMetabelianBoundaryParameter M j hj hfield Q ell v).val
            (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) T) a)) =
        TopologicalAbelianization.map p (boundaryPlaceInertiaHom M j hj hfield Q v a) := by
  intro T G p hfinite a
  exact congrArg (metabelianAbelianProjection _)
    (curveMetabelianBoundaryParameter_apply_mk M j hj hfield Q ell v a)

/-- The actual common metabelian cusp parameter with unit one induces the
identical primary parameter at each specified corresponding boundary place. -/
theorem curveMarkedPrimary_boundary_of_retained_conjugate_parameters
    {K F L Ω Λ : Type} {P : Type u₁} {Q : Type u₂} {Γ : Type u₃}
    [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Field L] [Algebra K F] [Algebra K L] [IsCurveOver K F] [IsCurveOver K L]
    (M : CurveModel K F) (N : CurveModel K L)
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y] [CompactSpace X] [CompactSpace Y]
    (jX : X ⟶ M.C) (jY : Y ⟶ N.C) [IsOpenImmersion jX] [IsOpenImmersion jY]
    (hjX : DenseRange jX) (hjY : DenseRange jY)
    [Algebra F X.functionField] [Algebra L Y.functionField]
    (hX : algebraMap F X.functionField = (jX.denseFieldMap hjX).comp M.ffEquiv.toRingHom)
    (hY : algebraMap L Y.functionField = (jY.denseFieldMap hjY).comp N.ffEquiv.toRingHom)
    [Field Ω] [Field Λ] [Algebra X.functionField Ω] [Algebra Y.functionField Λ]
    [Algebra F Ω] [Algebra L Λ] [IsScalarTower F X.functionField Ω]
    [IsScalarTower L Y.functionField Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    [IsSepClosure X.functionField Ω] [IsSepClosure Y.functionField Λ]
    [IsSepClosure F Ω] [IsSepClosure L Λ] [Algebra K Ω] [Algebra K Λ]
    [∀ v : M.openBoundaryPlaces jX, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces jX, IsScalarTower v.val.toValuationSubring F Ω]
    [∀ v : M.openBoundaryPlaces jX, IsScalarTower K v.val.toValuationSubring Ω]
    [∀ w : N.openBoundaryPlaces jY, Algebra w.val.toValuationSubring Λ]
    [∀ w : N.openBoundaryPlaces jY, IsScalarTower w.val.toValuationSubring L Λ]
    [∀ w : N.openBoundaryPlaces jY, IsScalarTower K w.val.toValuationSubring Λ]
    (A : ∀ v : M.openBoundaryPlaces jX,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    (B : ∀ w : N.openBoundaryPlaces jY,
      Ideal (normalizationCommAlgCat w.val.toValuationSubring Λ))
    [∀ v, (A v).IsMaximal] [∀ w, (B w).IsMaximal]
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [Group Γ]
    (p : P →* Γ) (q : Q →* Γ) (Φ : P ≃ₜ* Q) (hΦ : ∀ x, q (Φ x) = p x)
    (ell : ℕ) [Fact ell.Prime]
    (τ : M.openBoundaryPlaces jX ≃ N.openBoundaryPlaces jY)
    (u : ℤ_[ell]ˣ) (hu : u = 1) :
    let T := (primeToRootsSystem K K).inverseLimit
    let R := T ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) T
    let G := Aut (fiber (X.genericExtensionMorphism Ω))
    let H := Aut (fiber (Y.genericExtensionMorphism Λ))
    let π₁ := ContinuousMonoidHom.quotientMk (proCResidualCore (FiniteGroupClass.pGroup ell) G)
    let π₂ := ContinuousMonoidHom.quotientMk (proCResidualCore (FiniteGroupClass.pGroup ell) H)
    let : Finite (M.openBoundaryPlaces jX) := M.openBoundaryPlaces_finite jX
    let : Finite (N.openBoundaryPlaces jY) := N.openBoundaryPlaces_finite jY
    let b₁ := fun v => (curveMetabelianBoundaryParameter M jX hjX hX A ell v).val
    let b₂ := fun w => (curveMetabelianBoundaryParameter N jY hjY hY B ell w).val
    ∀ (E₁ : MaxSolvQuot _ 2 ≃ₜ* p.ker) (E₂ : MaxSolvQuot _ 2 ≃ₜ* q.ker)
      (e : Multiplicative ℤ_[ell] ≃ R),
      (∀ v, ∃ d, q d = 1 ∧ ∀ z : ℤ_[ell],
        Φ (E₁ (b₁ v (e (Multiplicative.ofAdd z)))).val =
          d * (E₂ (b₂ (τ v) (e (Multiplicative.ofAdd (u.val * z))))).val * d⁻¹) →
      let D := (E₁.trans (kernelContinuousMulEquiv Φ p q hΦ)).trans E₂.symm
      ∀ v z, metabelianInducedAbelianEquiv D
          (TopologicalAbelianization.map π₁ (boundaryPlaceInertiaHom M jX hjX hX A v z)) =
        TopologicalAbelianization.map π₂ (boundaryPlaceInertiaHom N jY hjY hY B (τ v) z) := by
  intro T R G H π₁ π₂ fM fN b₁ b₂ E₁ E₂ e h D v z
  subst u
  obtain ⟨d, hd, hx⟩ := h v
  let w := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) T) z
  obtain ⟨t, ht⟩ := e.surjective w
  have hr : Φ (E₁ (b₁ v w)).val = d * (E₂ (b₂ (τ v) w)).val * d⁻¹ := by
    simpa only [Units.val_one, one_mul, ofAdd_toAdd, ht] using hx (Multiplicative.toAdd t)
  have hp := markedPrimary_apply_of_retained_geometric_conjugate
    p q Φ hΦ E₁ E₂ (b₁ v w) (b₂ (τ v) w) d hd hr
  have hs := curveMetabelianBoundaryParameter_project_quotient_mk M jX hjX hX A ell v z
  have ht := curveMetabelianBoundaryParameter_project_quotient_mk N jY hjY hY B ell (τ v) z
  exact (congrArg (metabelianInducedAbelianEquiv D) hs).symm.trans (hp.trans ht)

end AnabelianGeometry.WeightFiltration
