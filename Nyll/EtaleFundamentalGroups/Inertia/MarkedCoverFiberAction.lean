/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.SurjectiveActionDoubleCoset
public import Nyll.EtaleFundamentalGroups.Inertia.RetainedCoverDoubleCosets

/-!
# Transport of actual deck actions on cover place fibres

A marked isomorphism carrying the downstairs inertia up to the specified
conjugation acts on each transitive cover fibre through the induced deck
isomorphism. The representative formula preserves the original action.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Inertia

/-- The corresponding cover fibres are equivariant for the induced deck map.
For each side the inertia image is the stabilizer of its specified place. -/
theorem exists_markedCoverFiber_equiv
    {G₁ G₂ D₁ D₂ X₁ X₂ : Type*} [Group G₁] [Group G₂] [Group D₁] [Group D₂]
    [MulAction D₁ X₁] [MulAction D₂ X₂]
    [MulAction.IsPretransitive D₁ X₁] [MulAction.IsPretransitive D₂ X₂]
    (ρ₁ : G₁ →* D₁) (ρ₂ : G₂ →* D₂)
    (hρ₁ : Function.Surjective ρ₁) (hρ₂ : Function.Surjective ρ₂)
    (e : G₁ ≃* G₂) (μ : D₁ ≃* D₂) (hρ : ∀ g, ρ₂ (e g) = μ (ρ₁ g))
    (I : Subgroup G₁) (J : Subgroup G₂) (d : G₂)
    (hI : (I.map e.toMonoidHom).map (MulAut.conj d).toMonoidHom = J)
    (w₁ : X₁) (w₂ : X₂)
    (h₁ : I.map ρ₁ = MulAction.stabilizer D₁ w₁)
    (h₂ : J.map ρ₂ = MulAction.stabilizer D₂ w₂) :
    ∃ h : X₁ ≃ X₂,
      (∀ g : G₁, h (ρ₁ g • w₁) = ρ₂ (e g * d⁻¹) • w₂) ∧
      ∀ (ζ : D₁) (w : X₁), h (ζ • w) = μ ζ • h w := by
  have hker : ρ₁.ker.map e.toMonoidHom = ρ₂.ker := by
    ext z
    obtain ⟨g, rfl⟩ := e.surjective z
    constructor
    · rintro ⟨a, ha, hag⟩
      have h : a = g := e.injective hag
      change ρ₂ (e g) = 1
      rw [hρ, ← h, MonoidHom.mem_ker.mp ha, map_one]
    · intro hg
      refine ⟨g, ?_, rfl⟩
      apply MonoidHom.mem_ker.mpr
      apply μ.injective
      exact (hρ g).symm.trans ((MonoidHom.mem_ker.mp hg).trans (map_one μ).symm)
  let e₁ := doubleCosetEquivOfSurjectiveAction ρ₁ hρ₁ ρ₁.ker I rfl w₁ h₁
  let e₂ := doubleCosetEquivOfSurjectiveAction ρ₂ hρ₂ ρ₂.ker J rfl w₂ h₂
  let E := markedCoverDoubleCosetEquiv e ρ₁.ker ρ₂.ker I J d hker hI
  let h := (e₁.symm.trans E).trans e₂
  have hrep (g : G₁) : h (ρ₁ g • w₁) = ρ₂ (e g * d⁻¹) • w₂ := by
    change e₂ (E (e₁.symm (ρ₁ g • w₁))) = _
    have hg : e₁.symm (ρ₁ g • w₁) = DoubleCoset.mk ρ₁.ker I g :=
      e₁.symm_apply_apply (DoubleCoset.mk ρ₁.ker I g)
    rw [hg]
    rfl
  refine ⟨h, hrep, ?_⟩
  intro ζ w
  obtain ⟨b, hb⟩ := MulAction.exists_smul_eq D₁ w₁ w
  obtain ⟨g, rfl⟩ := hρ₁ b
  obtain ⟨a, ha⟩ := hρ₁ ζ
  rw [← hb]
  have hleft : ζ • (ρ₁ g • w₁) = ρ₁ (a * g) • w₁ := by
    rw [map_mul, ha, mul_smul]
  have hright : ρ₂ (e (a * g) * d⁻¹) • w₂ =
      μ ζ • (ρ₂ (e g * d⁻¹) • w₂) := by
    rw [map_mul e, mul_assoc, map_mul, hρ a, ha, mul_smul]
  exact (congrArg h hleft).trans ((hrep (a * g)).trans
    (hright.trans (congrArg (fun x : X₂ => μ ζ • x) (hrep g).symm)))

end EtaleFundamentalGroups.Inertia
