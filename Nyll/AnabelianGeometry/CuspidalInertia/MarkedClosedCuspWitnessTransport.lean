/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.CuspidalInertia.MarkedClosedCuspDecompositionTransport

/-! # Transport of paired local normalization witnesses -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.CuspidalInertia

open ProCGroups

/-- Normalize on each curve at its actual chosen prime and then use the
same geometric conjugator for inertia, decomposition and all parameters. -/
theorem markedKernel_closedCusp_transport_of_exists
    {G₁ G₂ A₁ A₂ Γ S₁ S₂ T : Type*}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    [Group A₁] [TopologicalSpace A₁] [Group A₂] [TopologicalSpace A₂] [Group Γ]
    (q₁ : A₁ →* Γ) (q₂ : A₂ →* Γ) (Φ : A₁ ≃ₜ* A₂)
    (hΦ : ∀ x, q₂ (Φ x) = q₁ x)
    (E₁ : G₁ ≃ₜ* q₁.ker) (E₂ : G₂ ≃ₜ* q₂.ker)
    (J₁ : Subgroup G₁) (J₂ : Subgroup G₂) (a : G₂)
    (D₁ : S₁ → Subgroup A₁) (D₂ : S₂ → Subgroup A₂)
    (valid₁ contracts₁ : S₁ → Prop) (valid₂ contracts₂ : S₂ → Prop)
    (b₁ : T → G₁) (b₂ : T → G₂) :
    let e := (E₁.trans (kernelContinuousMulEquiv Φ q₁ q₂ hΦ)).trans E₂.symm
    let ι₁ := q₁.ker.subtype.comp E₁.toMonoidHom
    let ι₂ := q₂.ker.subtype.comp E₂.toMonoidHom
    (∃ s₁, valid₁ s₁ ∧ contracts₁ s₁ ∧ D₁ s₁ = Subgroup.normalizer (J₁.map ι₁).carrier) →
    (∃ s₂, valid₂ s₂ ∧ contracts₂ s₂ ∧ D₂ s₂ = Subgroup.normalizer (J₂.map ι₂).carrier) →
    ((J₁.map e.toMonoidHom).map (MulAut.conj a).toMonoidHom = J₂) →
    (∀ t, MulAut.conj a (e (b₁ t)) = b₂ t) →
    ∃ s₁ s₂, valid₁ s₁ ∧ valid₂ s₂ ∧ contracts₁ s₁ ∧ contracts₂ s₂ ∧
      (((J₁.map ι₁).map Φ.toMonoidHom).map (MulAut.conj (ι₂ a)).toMonoidHom = J₂.map ι₂) ∧
      ((D₁ s₁).map Φ.toMonoidHom).map (MulAut.conj (ι₂ a)).toMonoidHom = D₂ s₂ ∧
      ∀ t, MulAut.conj (ι₂ a) (Φ (ι₁ (b₁ t))) = ι₂ (b₂ t) := by
  intro e ι₁ ι₂ h₁ h₂ hgeom hparam
  obtain ⟨s₁, hv₁, hc₁, hD₁⟩ := h₁
  obtain ⟨s₂, hv₂, hc₂, hD₂⟩ := h₂
  obtain ⟨hI, hD⟩ := markedKernel_closedCusp_decomposition_transport
    q₁ q₂ Φ hΦ E₁ E₂ J₁ J₂ (D₁ s₁) (D₂ s₂) a hD₁ hD₂ hgeom
  exact ⟨s₁, s₂, hv₁, hv₂, hc₁, hc₂, hI, hD, fun t =>
    (markedKernel_conj_intertwines q₁ q₂ Φ hΦ E₁ E₂ a (b₁ t)).trans (congrArg ι₂ (hparam t))⟩

end AnabelianGeometry.CuspidalInertia
