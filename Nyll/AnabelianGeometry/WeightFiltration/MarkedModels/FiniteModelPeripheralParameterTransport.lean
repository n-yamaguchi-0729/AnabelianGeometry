module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedModelPreimageTransport
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PeripheralComparisonCorrection

/-! # Reflect the common inertia unit from the literal marked finite models -/

public section

namespace AnabelianGeometry.WeightFiltration

open AnabelianGeometry.ArithmeticIsomorphisms

private theorem lift_adjusted_parameter_action
    {A P Γ Δ R : Type*} [Group A] [Group P] [Group Γ] [Group Δ] [Monoid R]
    (m : A →* P) (p : P →* Γ) (a : A →* Δ) (i : Δ →* Γ)
    (hlabel : ∀ z, p (m z) = i (a z))
    (s : R → P) (S : R → A) (c : P) (δ : Δ) (hδ : p c = i δ)
    (hS : ∀ z, m (S z) = c * s z * c⁻¹) (v : Rˣ)
    (h : ∃ g : A, a g = δ ∧ ∀ z, g * S z * g⁻¹ = S (v.val * z)) :
    ∃ d : P, p c = p d ∧ ∀ z, d * s z * d⁻¹ = s (v.val * z) := by
  obtain ⟨g, hg, haction⟩ := h
  let d := c⁻¹ * m g * c
  have hd : p (m g) = p c := (hlabel g).trans ((congrArg i hg).trans hδ.symm)
  refine ⟨d, ?_, ?_⟩
  · change p c = p (c⁻¹ * m g * c)
    rw [map_mul, map_mul, map_inv, hd, inv_mul_cancel, one_mul]
  · intro z
    have he := congrArg m (haction z)
    rw [map_mul, map_mul, map_inv, hS, hS] at he
    calc
      d * s z * d⁻¹ = c⁻¹ * (m g * (c * s z * c⁻¹) * (m g)⁻¹) * c := by
        dsimp only [d]
        group
      _ = c⁻¹ * (c * s (v.val * z) * c⁻¹) * c := congrArg (fun w => c⁻¹ * w * c) he
      _ = s (v.val * z) := by group

/-- Recover the conjugated inertia parameter equality in the original marked
groups from the two literal finite-model comparisons. The cyclotomic lifts
are taken in the split groups and moved through those same comparisons. -/
theorem markedModelPreimage_reflect_peripheral_common_unit
    {P Q A B Γ Δ R V : Type*}
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    [Group Γ] [TopologicalSpace Γ] [Group Δ] [Monoid R]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (H : Subgroup Γ)
    (a : A →* Δ) (b : B →* Δ) (i : Δ →* Γ) (hi : Function.Injective i)
    (S : MarkedModelPreimage p a H i) (T : MarkedModelPreimage q b H i)
    (e : OverQuotientEquiv p.toMonoidHom q.toMonoidHom)
    (s : V → R → P) (t : V → R → Q) (sE : V → R → A) (tE : V → R → B)
    (c₁ : P) (c₂ : Q) (δ₁ δ₂ : Δ) (hc₁ : p c₁ = i δ₁) (hc₂ : q c₂ = i δ₂)
    (u v₁ v₂ : Rˣ)
    (hS : ∀ v z, (S.equiv (sE v z)).val = c₁ * s v z * c₁⁻¹)
    (hT : ∀ v z, (T.equiv (tE v z)).val = c₂ * t v z * c₂⁻¹)
    (h₁ : ∀ v, ∃ g : A, a g = δ₁ ∧ ∀ z, g * sE v z * g⁻¹ = sE v (v₁.val * z))
    (h₂ : ∀ v, ∃ g : B, b g = δ₂ ∧ ∀ z, g * tE v z * g⁻¹ = tE v (v₂.val * z))
    (h : let β := e.transportThroughMarkedModels p q H a b i hi S T
      ∀ v, ∃ g : B, b g = 1 ∧ ∀ z,
        β.val (sE v z) = g * tE v (u.val * z) * g⁻¹) :
    ∀ v, ∃ d : Q, q d = 1 ∧ ∀ z,
      e.val (s v z) = d * t v ((v₂ * u * v₁⁻¹).val * z) * d⁻¹ := by
  let m₁ := (H.comap p.toMonoidHom).subtype.comp S.equiv.toMonoidHom
  let m₂ := (H.comap q.toMonoidHom).subtype.comp T.equiv.toMonoidHom
  apply peripheral_common_unit_of_corrected_comparison p.toMonoidHom q.toMonoidHom
    e.val.toMonoidHom e.property s t c₁ c₂ u v₁ v₂
  intro w
  obtain ⟨d₁, hd₁, h₁act⟩ := lift_adjusted_parameter_action m₁ p.toMonoidHom a i S.label
    (s w) (sE w) c₁ δ₁ hc₁ (hS w) v₁ (h₁ w)
  obtain ⟨d₂, hd₂, h₂act⟩ := lift_adjusted_parameter_action m₂ q.toMonoidHom b i T.label
    (t w) (tE w) c₂ δ₂ hc₂ (hT w) v₂ (h₂ w)
  obtain ⟨g, hg, hβ⟩ := h w
  have hg' : q.toMonoidHom (m₂ g) = 1 := (T.label g).trans ((congrArg i hg).trans i.map_one)
  refine ⟨d₁, d₂, c₂⁻¹ * m₂ g * c₂, hd₁, hd₂, ?_, h₁act, h₂act, ?_⟩
  · rw [map_mul, map_mul, map_inv, hg', mul_one, inv_mul_cancel]
  · intro z
    have hcomm := OverQuotientEquiv.transportThroughMarkedModels_square p q H a b i hi S T e
      (sE w z)
    change m₂ ((e.transportThroughMarkedModels p q H a b i hi S T).val (sE w z)) =
      e.val (m₁ (sE w z)) at hcomm
    have hs : m₁ (sE w z) = c₁ * s w z * c₁⁻¹ := hS w z
    have ht : m₂ (tE w (u.val * z)) = c₂ * t w (u.val * z) * c₂⁻¹ := hT w _
    rw [hs, hβ z, map_mul, map_mul, map_inv, ht] at hcomm
    refine hcomm.symm.trans ?_
    group

end AnabelianGeometry.WeightFiltration
