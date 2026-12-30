/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence

/-!
# Reversing an original marked arithmetic map

Restriction to actual kernels and passage to the original abelianizations commute with
inversion. Thus recognition applied to the original marked map and its inverse produces
correspondence in opposite directions for the same abelian equivalence.
-/

@[expose] public section

namespace ProCGroups

/-- The inverse of a marked equivalence has the reversed original marking. -/
theorem markedEquiv_symm_over_base
    {P Q Γ : Type*} [Group P] [TopologicalSpace P]
    [Group Q] [TopologicalSpace Q] [Group Γ]
    (e : P ≃ₜ* Q) (qP : P →* Γ) (qQ : Q →* Γ)
    (he : ∀ x, qQ (e x) = qP x) (y : Q) :
    qP (e.symm y) = qQ y :=
  (he (e.symm y)).symm.trans (congrArg qQ (e.apply_symm_apply y))

/-- Restricting the reversed arithmetic map gives the inverse actual kernel equivalence. -/
theorem kernelContinuousMulEquiv_symm
    {P Q Γ : Type*} [Group P] [TopologicalSpace P]
    [Group Q] [TopologicalSpace Q] [Group Γ]
    (e : P ≃ₜ* Q) (qP : P →* Γ) (qQ : Q →* Γ)
    (he : ∀ x, qQ (e x) = qP x)
    (hback : ∀ y, qP (e.symm y) = qQ y) :
    kernelContinuousMulEquiv e.symm qQ qP hback =
      (kernelContinuousMulEquiv e qP qQ he).symm := by
  ext y
  rfl

namespace FiniteStepSolvableQuotients

open ProCGroups.Abelian

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G]
variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable [CompactSpace H]

/-- Reversing an actual metabelian equivalence reverses the induced original abelian map. -/
theorem metabelianInducedAbelianEquiv_symm
    (e : MaxSolvQuot G 2 ≃ₜ* MaxSolvQuot H 2) :
    metabelianInducedAbelianEquiv e.symm = (metabelianInducedAbelianEquiv e).symm := by
  ext a
  obtain ⟨x, rfl⟩ := metabelianAbelianProjection_surjective H a
  rw [metabelianInducedAbelianEquiv_projection]
  apply (metabelianInducedAbelianEquiv e).injective
  rw [ContinuousMulEquiv.apply_symm_apply,
    metabelianInducedAbelianEquiv_projection, e.apply_symm_apply]

/-- The literal kernel construction used for the original marked curve maps
induces inverse abelian maps when the arithmetic map is reversed. -/
theorem metabelianKernelInducedAbelianEquiv_symm
    {P Q Γ : Type*} [Group P] [TopologicalSpace P]
    [Group Q] [TopologicalSpace Q] [Group Γ]
    (Φ : P ≃ₜ* Q) (qP : P →* Γ) (qQ : Q →* Γ)
    (hΦ : ∀ x, qQ (Φ x) = qP x)
    (hback : ∀ y, qP (Φ.symm y) = qQ y)
    (E₁ : MaxSolvQuot G 2 ≃ₜ* qP.ker) (E₂ : MaxSolvQuot H 2 ≃ₜ* qQ.ker) :
    metabelianInducedAbelianEquiv
        ((E₂.trans (kernelContinuousMulEquiv Φ.symm qQ qP hback)).trans E₁.symm) =
      (metabelianInducedAbelianEquiv
        ((E₁.trans (kernelContinuousMulEquiv Φ qP qQ hΦ)).trans E₂.symm)).symm := by
  have hreverse :
      (E₂.trans (kernelContinuousMulEquiv Φ.symm qQ qP hback)).trans E₁.symm =
        ((E₁.trans (kernelContinuousMulEquiv Φ qP qQ hΦ)).trans E₂.symm).symm := by
    rw [kernelContinuousMulEquiv_symm Φ qP qQ hΦ hback]
    rfl
  rw [hreverse, metabelianInducedAbelianEquiv_symm]

end FiniteStepSolvableQuotients
end ProCGroups
