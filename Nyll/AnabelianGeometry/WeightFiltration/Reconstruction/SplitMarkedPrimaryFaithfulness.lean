module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitRationalConfigurationIARigidity
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence

/-! # The original split marked outer class is determined by its primary map -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem kernelMap_symm_trans_apply
    {A B G D Γ : Type*} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D] [Group Γ]
    (q : A →* Γ) (r : B →* Γ) (E : G ≃ₜ* q.ker) (F : D ≃ₜ* r.ker)
    (e f : OverQuotientEquiv q r) (x : G) :
    let ψ := e.symm.trans f
    let Kₑ := (E.trans (kernelContinuousMulEquiv e.val q r e.property)).trans F.symm
    let Kf := (E.trans (kernelContinuousMulEquiv f.val q r f.property)).trans F.symm
    let Kψ := (F.trans (kernelContinuousMulEquiv ψ.val r r ψ.property)).trans F.symm
    Kψ (Kₑ x) = Kf x := by
  intro ψ Kₑ Kf Kψ
  have he (v : G) : (F (Kₑ v)).val = e.val (E v).val :=
    congrArg Subtype.val
      (F.apply_symm_apply (kernelContinuousMulEquiv e.val q r e.property (E v)))
  have hf (v : G) : (F (Kf v)).val = f.val (E v).val :=
    congrArg Subtype.val
      (F.apply_symm_apply (kernelContinuousMulEquiv f.val q r f.property (E v)))
  have hp (v : D) : (F (Kψ v)).val = ψ.val (F v).val :=
    congrArg Subtype.val
      (F.apply_symm_apply (kernelContinuousMulEquiv ψ.val r r ψ.property (F v)))
  apply F.injective
  apply Subtype.ext
  change (F (Kψ (Kₑ x))).val = (F (Kf x)).val
  rw [hp, he, hf]
  change f.val (e.val.symm (e.val (E x).val)) = f.val (E x).val
  rw [e.val.symm_apply_apply]

/-- When two actual marked maps of split hyperbolic rational configurations
induce the same primary abelian map, they differ by target geometric inner
conjugation. This uses rigidity of the actual arithmetic quotient. -/
theorem bare_rationalConfiguration_geometricInnerRelated_of_equal_primary
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime] :
    let q := (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom
    let r := (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom
    ∀ e f : OverQuotientEquiv q r,
      rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell e.val e.property =
        rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell f.val f.property →
      GeometricInnerRelated e f := by
  intro q r e f h
  let ψ := e.symm.trans f
  let gₑ := rationalConfigurationMarkedGeometricEquiv k κ s t Ω₁ Ω₂ ell e.val e.property
  let gf := rationalConfigurationMarkedGeometricEquiv k κ s t Ω₁ Ω₂ ell f.val f.property
  let gψ := rationalConfigurationMarkedGeometricEquiv k κ t t Ω₂ Ω₂ ell ψ.val ψ.property
  have hcomp (z : MaxSolvQuot (rationalConfigurationProPGroup k κ s Ω₁ ell) 2) :
      gψ (gₑ z) = gf z := by
    apply kernelMap_symm_trans_apply q r _ _ e f z
  have hIA (a : TopologicalAbelianization (rationalConfigurationProPGroup k κ t Ω₂ ell)) :
      rationalConfigurationMarkedPrimaryEquiv k κ t t Ω₂ Ω₂ ell ψ.val ψ.property a = a := by
    let αₑ := metabelianInducedAbelianEquiv gₑ
    let αf := metabelianInducedAbelianEquiv gf
    have heq : αₑ = αf := h
    obtain ⟨z, hz⟩ := metabelianAbelianProjection_surjective _ (αₑ.symm a)
    have ha : αₑ (metabelianAbelianProjection _ z) = a :=
      (congrArg αₑ hz).trans (αₑ.apply_symm_apply a)
    have hc := metabelianInducedAbelianEquiv_projection gψ (gₑ z)
    rw [hcomp, ← metabelianInducedAbelianEquiv_projection gₑ,
      ← metabelianInducedAbelianEquiv_projection gf] at hc
    change metabelianInducedAbelianEquiv gψ (αₑ (metabelianAbelianProjection _ z)) =
      αf (metabelianAbelianProjection _ z) at hc
    rw [← heq, ha] at hc
    exact hc
  obtain ⟨d, hd, hdψ⟩ :=
    bare_rationalConfiguration_retainedIA k κ t ht Ω₂ ell ψ.val ψ.property hIA
  refine ⟨d, hd, ?_⟩
  intro z
  have hz := hdψ (e.val z)
  change f.val (e.val.symm (e.val z)) = d * e.val z * d⁻¹ at hz
  rw [e.val.symm_apply_apply] at hz
  exact hz

end AnabelianGeometry.WeightFiltration
