/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveConstantMixed
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationCriterionFibreTransport

/-! # Transport of the open mixed specialization from the actual completion -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The actual coefficient-extension projection on the generic open and
an identification of the closed tame groups transport the completed mixed
specialization with its finite quotient criterion. -/
theorem exists_originalOpenMixedSpecialization_of_completedComparison
    (sigma : Set ℕ) (K L : Type u) [Field K] [Field L] [CharZero K]
    [IsAlgClosed K] [IsAlgClosed L] [Algebra K L]
    {C U W : Scheme.{u}} [IsIntegral C] [IsIntegral U] [CompactSpace U] [ConnectedSpace W]
    (c : C ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j]
    (P : W ⟶ U) (g : W ⟶ Spec (.of L)) (hP : IsPullback g P (Spec.algebraMap K L) (j ≫ c))
    {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ W) (y : Spec (.of Λ) ⟶ U) (t : fiber (x ≫ P) ≅ fiber y)
    {G H : Type (u + 1)} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H]
    (e : G ≃ₜ* H)
    (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := G) sigma)
    (hs : Function.Surjective sp) (hcrit : FiniteSpecializationFactorCriterion sp) :
    let q := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom P x)
    let eₛ := MixedAbelianProSigma.congr sigma e
    ∃ (E : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma ≃ₜ*
          MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(y)) sigma)
      (S : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(y)) sigma →ₜ*
        MixedAbelianProSigma.Quotient (G := H) sigma),
      (∀ v : π₁ᵉᵗ(x), E (MixedAbelianProSigma.mk sigma v) =
          MixedAbelianProSigma.mk sigma (q v)) ∧
      (∀ v, S (E v) = eₛ (sp v)) ∧ Function.Surjective S ∧
      FiniteSpecializationFactorCriterion S := by
  intro q eₛ
  obtain ⟨E, _, hE, _, _, _⟩ :=
    exists_mixedAndAbelianEquiv_constantExtension_coefficientActions sigma K L c j P g hP x y t
  let S := (ContinuousMonoidHom.toContinuousMonoidHom eₛ).comp
    (sp.comp (ContinuousMonoidHom.toContinuousMonoidHom E.symm))
  have hS (v : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma) : S (E v) = eₛ (sp v) :=
    congrArg (fun w => eₛ (sp w)) (E.symm_apply_apply v)
  exact ⟨E, S, hE, hS, eₛ.surjective.comp (hs.comp E.symm.surjective),
    finiteSpecializationFactorCriterion_of_comparisonSquare sp S E eₛ hS hcrit⟩

end AnabelianGeometry.WeightFiltration
