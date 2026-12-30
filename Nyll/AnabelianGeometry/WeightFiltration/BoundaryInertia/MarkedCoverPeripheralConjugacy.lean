module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TranslatedCoverInertiaParameter

/-! # Peripheral transport under the same place representatives -/

public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

/-- The relation between lifted representatives in the two cover place fibres
turns a conjugate subgroup correspondence into equality at the translated
primes. -/
theorem markedPeripheral_map_translate_of_related_representatives
    {A B : Type*} [Group A] [Group B]
    (Φ : A ≃* B) (I₁ : Subgroup A) (I₂ : Subgroup B)
    (d : B) (s₁ : A) (s₂ : B) (hs : s₂ = Φ s₁ * d⁻¹)
    (hI : (I₁.map Φ.toMonoidHom).map (MulAut.conj d).toMonoidHom = I₂) :
    (I₁.map (MulAut.conj s₁).toMonoidHom).map Φ.toMonoidHom =
      I₂.map (MulAut.conj s₂).toMonoidHom := by
  have he : Φ.toMonoidHom.comp (MulAut.conj s₁).toMonoidHom =
      (MulAut.conj s₂).toMonoidHom.comp
        ((MulAut.conj d).toMonoidHom.comp Φ.toMonoidHom) := by
    apply MonoidHom.ext
    intro x
    change Φ (s₁ * x * s₁⁻¹) = s₂ * (d * Φ x * d⁻¹) * s₂⁻¹
    have hs' : s₂ * d = Φ s₁ := by rw [hs, inv_mul_cancel_right]
    calc
      _ = (s₂ * d) * Φ x * (s₂ * d)⁻¹ := by
        rw [hs', map_mul, map_mul, map_inv]
      _ = _ := by simp only [mul_inv_rev, mul_assoc]
  calc
    _ = ((I₁.map Φ.toMonoidHom).map (MulAut.conj d).toMonoidHom).map
        (MulAut.conj s₂).toMonoidHom := by
      simp only [Subgroup.map_map, he]
    _ = _ := congrArg (fun D : Subgroup B => D.map (MulAut.conj s₂).toMonoidHom) hI

/-- When the original arithmetic decomposition is the normalizer of the
original geometric inertia, the same lifted place relation transports both
translated arithmetic peripheral images. -/
theorem markedPeripheral_map_both_translates
    {G₁ G₂ A₁ A₂ : Type*} [Group G₁] [Group G₂] [Group A₁] [Group A₂]
    (e : G₁ ≃* G₂) (Φ : A₁ ≃* A₂) (ι₁ : G₁ →* A₁) (ι₂ : G₂ →* A₂)
    (hΦ : ∀ g, Φ (ι₁ g) = ι₂ (e g))
    (I₁ : Subgroup A₁) (I₂ : Subgroup A₂)
    (D₁ : Subgroup A₁) (D₂ : Subgroup A₂)
    (hD₁ : D₁ = Subgroup.normalizer (I₁ : Set A₁))
    (hD₂ : D₂ = Subgroup.normalizer (I₂ : Set A₂))
    (d : G₂) (g₁ : G₁) (g₂ : G₂) (hg : g₂ = e g₁ * d⁻¹)
    (hI : (I₁.map Φ.toMonoidHom).map (MulAut.conj (ι₂ d)).toMonoidHom = I₂) :
    ((I₁.map (MulAut.conj (ι₁ g₁)).toMonoidHom).map Φ.toMonoidHom =
      I₂.map (MulAut.conj (ι₂ g₂)).toMonoidHom) ∧
    ((D₁.map (MulAut.conj (ι₁ g₁)).toMonoidHom).map Φ.toMonoidHom =
      D₂.map (MulAut.conj (ι₂ g₂)).toMonoidHom) := by
  have hs : ι₂ g₂ = Φ (ι₁ g₁) * (ι₂ d)⁻¹ := by
    rw [hg, map_mul, map_inv, hΦ]
  have hD : (D₁.map Φ.toMonoidHom).map (MulAut.conj (ι₂ d)).toMonoidHom = D₂ := by
    rw [hD₁, hD₂, Subgroup.map_equiv_normalizer_eq, Subgroup.map_equiv_normalizer_eq, hI]
  exact ⟨markedPeripheral_map_translate_of_related_representatives
      Φ I₁ I₂ (ι₂ d) (ι₁ g₁) (ι₂ g₂) hs hI,
    markedPeripheral_map_translate_of_related_representatives
      Φ D₁ D₂ (ι₂ d) (ι₁ g₁) (ι₂ g₂) hs hD⟩

end AnabelianGeometry.WeightFiltration
