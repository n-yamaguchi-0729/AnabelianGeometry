/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Tactic.Group
public import Nyll.AnabelianGeometry.CuspidalInertia.PeripheralRangeCorrespondence

/-! # Removing finite-cover marking corrections from the inertia comparison -/

public section

namespace AnabelianGeometry.WeightFiltration

/-- Replace each comparison correction by an element normalizing the
corresponding inertia with the same arithmetic label. The remaining
conjugator is geometric and the change of parameter is explicit. -/
theorem peripheral_parameter_of_corrected_comparison
    {P Q Γ T : Type*} [Group P] [Group Q] [Group Γ]
    (q₁ : P →* Γ) (q₂ : Q →* Γ) (Φ : P →* Q) (hΦ : ∀ a, q₂ (Φ a) = q₁ a)
    (s : T → P) (t : T → Q) (c₁ d₁ : P) (c₂ d₂ g : Q)
    (hc₁ : q₁ c₁ = q₁ d₁) (hc₂ : q₂ c₂ = q₂ d₂) (hg : q₂ g = 1)
    (χ₁ χ₂ : T ≃ T) (u : T → T)
    (hs : ∀ a, d₁ * s a * d₁⁻¹ = s (χ₁ a))
    (ht : ∀ a, d₂ * t a * d₂⁻¹ = t (χ₂ a))
    (h : ∀ a, Φ (c₁ * s a * c₁⁻¹) = c₂ * (g * t (u a) * g⁻¹) * c₂⁻¹) :
    ∃ z : Q, q₂ z = 1 ∧ ∀ a,
      Φ (s a) = z * t (χ₂ (u (χ₁.symm a))) * z⁻¹ := by
  let e₁ := c₁ * d₁⁻¹
  let e₂ := c₂ * d₂⁻¹
  let z := (Φ e₁)⁻¹ * e₂ * (d₂ * g * d₂⁻¹)
  have he₁ : q₁ e₁ = 1 := by
    change q₁ (c₁ * d₁⁻¹) = 1
    rw [map_mul, map_inv, hc₁, mul_inv_cancel]
  have he₂ : q₂ e₂ = 1 := by
    change q₂ (c₂ * d₂⁻¹) = 1
    rw [map_mul, map_inv, hc₂, mul_inv_cancel]
  have hz : q₂ z = 1 := by
    simp only [z, map_mul, map_inv, hΦ, he₁, he₂, hg, inv_one, mul_one, mul_inv_cancel]
  refine ⟨z, hz, ?_⟩
  intro a
  let b := χ₁.symm a
  have hleft : c₁ * s b * c₁⁻¹ = e₁ * s a * e₁⁻¹ := by
    rw [show a = χ₁ b from (χ₁.apply_symm_apply a).symm, ← hs b]
    dsimp only [e₁]
    group
  have hright : c₂ * (g * t (u b) * g⁻¹) * c₂⁻¹ =
      Φ e₁ * (z * t (χ₂ (u b)) * z⁻¹) * (Φ e₁)⁻¹ := by
    rw [← ht]
    dsimp only [z, e₂]
    group
  have heq := (congrArg Φ hleft).symm.trans ((h b).trans hright)
  rw [map_mul, map_mul, map_inv] at heq
  have heq' := congrArg (fun v : Q => (Φ e₁)⁻¹ * v * Φ e₁) heq
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using heq'

/-- If the two comparison corrections act by fixed units on all peripheral
parameters, the correction to the common unit is their single fixed ratio. -/
theorem peripheral_common_unit_of_corrected_comparison
    {P Q Γ R S : Type*} [Group P] [Group Q] [Group Γ] [Monoid R]
    (q₁ : P →* Γ) (q₂ : Q →* Γ) (Φ : P →* Q) (hΦ : ∀ a, q₂ (Φ a) = q₁ a)
    (s : S → R → P) (t : S → R → Q) (c₁ : P) (c₂ : Q)
    (u v₁ v₂ : Rˣ)
    (h : ∀ w : S, ∃ d₁ : P, ∃ d₂ g : Q,
      q₁ c₁ = q₁ d₁ ∧ q₂ c₂ = q₂ d₂ ∧ q₂ g = 1 ∧
      (∀ a, d₁ * s w a * d₁⁻¹ = s w (v₁.val * a)) ∧
      (∀ a, d₂ * t w a * d₂⁻¹ = t w (v₂.val * a)) ∧
      ∀ a, Φ (c₁ * s w a * c₁⁻¹) = c₂ * (g * t w (u.val * a) * g⁻¹) * c₂⁻¹) :
    ∀ w : S, ∃ z : Q, q₂ z = 1 ∧ ∀ a,
      Φ (s w a) = z * t w ((v₂ * u * v₁⁻¹).val * a) * z⁻¹ := by
  intro w
  obtain ⟨d₁, d₂, g, h₁, h₂, hg, hs, ht, hcomparison⟩ := h w
  obtain ⟨z, hz, he⟩ := peripheral_parameter_of_corrected_comparison q₁ q₂ Φ hΦ
    (s w) (t w) c₁ d₁ c₂ d₂ g h₁ h₂ hg v₁.mulLeft v₂.mulLeft (u.val * ·)
    hs ht hcomparison
  refine ⟨z, hz, fun a => (he a).trans ?_⟩
  change z * t w (v₂.val * (u.val * ((v₁⁻¹).val * a))) * z⁻¹ = _
  simp only [Units.val_mul, mul_assoc]

/-- The corrected parameter comparison gives the same conjugator for the
entire inertia image and its actual decomposition normalizer. -/
theorem peripheral_conjugateRanges_of_parameter
    {P Q R : Type*} [Group P] [Group Q] (Φ : P ≃* Q)
    (I : Subgroup P) (J : Subgroup Q) (D : Subgroup P) (E : Subgroup Q)
    (hD : D = Subgroup.normalizer (I : Set P)) (hE : E = Subgroup.normalizer (J : Set Q))
    (s : R → P) (t : R → Q) (u : R ≃ R) (z : Q)
    (hs : ∀ a, a ∈ I ↔ ∃ x, s x = a) (ht : ∀ a, a ∈ J ↔ ∃ x, t x = a)
    (h : ∀ x, Φ (s x) = z * t (u x) * z⁻¹) :
    I.map Φ.toMonoidHom = J.map (MulAut.conj z).toMonoidHom ∧
      D.map Φ.toMonoidHom = E.map (MulAut.conj z).toMonoidHom := by
  have hI : I.map Φ.toMonoidHom = J.map (MulAut.conj z).toMonoidHom := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨b, rfl⟩ := (hs x).mp hx
      exact ⟨t (u b), (ht _).mpr ⟨u b, rfl⟩, (h b).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨b, rfl⟩ := (ht y).mp hy
      obtain ⟨x, rfl⟩ := u.surjective b
      exact ⟨s x, (hs _).mpr ⟨x, rfl⟩, h x⟩
  refine ⟨hI, ?_⟩
  rw [hD, hE]
  exact AnabelianGeometry.CuspidalInertia.normalizer_map_eq_of_conjugate_image Φ I J z hI

end AnabelianGeometry.WeightFiltration
