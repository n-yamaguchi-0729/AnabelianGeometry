module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedModelPreimageTransport

/-! # The primary inertia scalar before and after a finite model comparison -/

public section

noncomputable section

open ProCGroups ProCGroups.Abelian AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- The exact common scalar on the original marked groups induces the
correspondingly corrected scalar on the same finite-model boundary parameters. -/
theorem markedModelPreimage_transport_primary_scalar
    {P Q A B Γ Δ R V W : Type*} [Monoid R]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [Group Γ] [TopologicalSpace Γ] [Group Δ]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (H : Subgroup Γ)
    (a : A →* Δ) (b : B →* Δ) (i : Δ →* Γ) (hi : Function.Injective i)
    (S : MarkedModelPreimage p a H i) (T : MarkedModelPreimage q b H i)
    (Φ : OverQuotientEquiv p.toMonoidHom q.toMonoidHom) (τ : V ≃ W)
    (s : V → R → TopologicalAbelianization a.ker) (t : W → R → TopologicalAbelianization b.ker)
    (s₀ : V → R → TopologicalAbelianization p.toMonoidHom.ker)
    (t₀ : W → R → TopologicalAbelianization q.toMonoidHom.ker)
    (u v₁ v₂ : Rˣ) :
    let α := TopologicalAbelianization.congr
      (kernelContinuousMulEquiv Φ.val p.toMonoidHom q.toMonoidHom Φ.property)
    let β₀ := Φ.transportThroughMarkedModels p q H a b i hi S T
    let β := TopologicalAbelianization.congr (kernelContinuousMulEquiv β₀.val a b β₀.property)
    let sAb := TopologicalAbelianization.congr (S.geometricKernelEquiv p a H i hi)
    let tAb := TopologicalAbelianization.congr (T.geometricKernelEquiv q b H i hi)
    (∀ v z, sAb (s v z) = s₀ v (v₁.val * z)) →
    (∀ w z, tAb (t w z) = t₀ w (v₂.val * z)) →
    (∀ v z, α (s₀ v z) = t₀ (τ v) (u.val * z)) →
    ∀ v z, β (s v z) = t (τ v) ((v₂⁻¹ * u * v₁).val * z) := by
  intro α β₀ β sAb tAb hs ht h v z
  have hSquare (w : TopologicalAbelianization a.ker) : tAb (β w) = α (sAb w) := by
    obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk a.ker w
    have hx := OverQuotientEquiv.transportThroughMarkedModels_geometricKernel_square
      p q H a b i hi S T Φ x
    simpa only [α, β, sAb, tAb, TopologicalAbelianization.congr_apply_mk] using
      congrArg (TopologicalAbelianization.mk _) hx
  have hmul : v₂.val * ((v₂⁻¹ * u * v₁).val * z) = u.val * (v₁.val * z) := by
    rw [← mul_assoc, ← Units.val_mul, ← mul_assoc v₂ (v₂⁻¹ * u) v₁,
      ← mul_assoc v₂ v₂⁻¹ u, mul_inv_cancel, one_mul, Units.val_mul, mul_assoc]
  apply tAb.injective
  rw [hSquare, hs, h, ht, hmul]

end AnabelianGeometry.WeightFiltration
