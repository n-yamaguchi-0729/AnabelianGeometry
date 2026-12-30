/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilTranslation
public import Nyll.AnabelianGeometry.FunctionField.CofiniteConstantAdditivity

/-!
# Additivity from one change of multiplicative pencil coordinates

Conjugating all scalings and one normalized projectivity determines
the field structure. There is no restriction on the characteristic.
-/

public section

namespace AnabelianGeometry.FiniteField.Pencil

open Filter

variable {K L : Type*} [Field K] [Field L] [Infinite K]

private theorem exists_scale_for_translation {u : K} (hu : u ≠ 1) (hu₀ : u ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ u ∧ shift u t ≠ 0 ∧ slope u t ≠ 0 := by
  have hpoly : ∀ᶠ t in cofinite, (u + 1 - t) * t ≠ 1 := by
    by_cases h : ∃ a : K, (u + 1 - a) * a = 1
    · obtain ⟨a, ha⟩ := h
      filter_upwards [eventually_cofinite_ne a, eventually_cofinite_ne (u + 1 - a)] with t ht he
      intro h
      apply mul_ne_zero (sub_ne_zero.mpr ht) (sub_ne_zero.mpr he)
      calc
        _ = (u + 1 - a) * a - (u + 1 - t) * t := by ring
        _ = 0 := by rw [ha, h, sub_self]
    · exact Eventually.of_forall fun t e => h ⟨t, e⟩
  obtain ⟨t, he, ht₀, ht, ht'⟩ := (hpoly.and ((eventually_cofinite_ne (0 : K)).and
    ((eventually_cofinite_ne (1 : K)).and (eventually_cofinite_ne u)))).exists
  have hd := mul_ne_zero ht₀ (sub_ne_zero.mpr (Ne.symm hu))
  refine ⟨t, ht₀, ht, ht', div_ne_zero (mul_ne_zero hu₀ (sub_ne_zero.mpr he.symm)) hd,
    div_ne_zero ?_ hd⟩
  rw [show (u + 1 - t) * t - u = (1 - t) * (t - u) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr ht.symm) (sub_ne_zero.mpr ht')

/-- Intertwining a single projectivity with its normalized counterpart
makes a multiplicative bijection additive. The formulas use totalized
division, so including the reciprocal pole is harmless. -/
theorem map_add_of_switch (ρ : K ≃* L) {u : K} (hu : u ≠ 1) (hu₀ : u ≠ 0)
    (h : ∀ t, ρ (switch u t) = switch (ρ u) (ρ t)) :
    ∀ x y, ρ (x + y) = ρ x + ρ y := by
  obtain ⟨t, ht₀, ht, ht', hb, ha⟩ := exists_scale_for_translation hu hu₀
  have h1 : ρ u ≠ 1 := fun he => hu (ρ.injective (he.trans (map_one ρ).symm))
  have h2 : ρ t ≠ 1 := fun he => ht (ρ.injective (he.trans (map_one ρ).symm))
  have h3 : ρ t ≠ ρ u := ρ.injective.ne ht'
  have h4 : ρ t ≠ 0 := fun he => ht₀ (ρ.injective (he.trans (map_zero ρ).symm))
  have hf : ∀ᶠ x in cofinite, ρ (shift u t + slope u t * x) =
      shift (ρ u) (ρ t) + slope (ρ u) (ρ t) * ρ x := by
    filter_upwards [eventually_switch_affine hu ht ht' ht₀,
      ρ.injective.tendsto_cofinite.eventually (eventually_switch_affine h1 h2 h3 h4)] with x hK hL
    rw [← hK, h, map_div₀, h, h, map_mul, h]
    exact hL
  let r := shift u t / slope u t
  have hr : r ≠ 0 := div_ne_zero hb ha
  have hinj : Function.Injective (fun x => r * x) := fun _ _ e => mul_left_cancel₀ hr e
  have hb' : ρ (shift u t) ≠ 0 := fun e => hb (ρ.injective (e.trans (map_zero ρ).symm))
  apply FunctionField.map_add_of_eventually_one_add_affine ρ
    (shift (ρ u) (ρ t) / ρ (shift u t)) (slope (ρ u) (ρ t) * ρ r / ρ (shift u t))
  filter_upwards [hinj.tendsto_cofinite.eventually hf] with x hx
  have he : slope u t * r = shift u t := mul_div_cancel₀ _ ha
  apply mul_left_cancel₀ hb'
  have ht₁ : shift u t * (1 + x) = shift u t + slope u t * (r * x) := by
    rw [mul_add, mul_one, ← mul_assoc, he]
  rw [← map_mul, ht₁, hx, map_mul]
  field_simp

end AnabelianGeometry.FiniteField.Pencil
