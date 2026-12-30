/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CofiniteProductScalings
public import Nyll.AnabelianGeometry.FunctionField.CofiniteConstantAdditivity
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Tactic.LinearCombination

/-! # A cyclic test for a field isomorphism in arbitrary characteristic -/

public section

open Filter

namespace AnabelianGeometry.FiniteField

variable {K L : Type*} [Field K] [Infinite K] [Field L]

omit [Infinite K] in
private theorem dilated_chart {a r : K} (ha : a ≠ 0) (har : r = 1 - a) (x : K) :
    a * (1 + r * x)⁻¹ = (1 + r / a * (1 + x))⁻¹ := by
  have h : 1 + r / a * (1 + x) = (1 + r * x) / a := by
    rw [div_mul_eq_mul_div, eq_div_iff ha, add_mul, div_mul_cancel₀ _ ha, har]
    ring
  rw [h, inv_div, div_eq_mul_inv]

omit [Infinite K] in
private theorem chart_scaling_eq (σ : K ≃* L) {a r : K} (ha : a ≠ 0)
    {c : L} (hc : c ≠ 0) (hr : r ≠ 0) (x : K)
    (h : (1 + c * σ (r / a * (1 + x)))⁻¹ =
      σ a * (1 + c * σ (r * x))⁻¹) :
    σ (1 + x) = (1 - σ a) / (c * σ r) + 1 * σ x := by
  have ha' := (map_ne_zero σ).mpr ha
  have hr' := (map_ne_zero σ).mpr hr
  have e := congrArg Inv.inv h
  rw [inv_inv, mul_inv, inv_inv, map_mul, map_mul, map_div₀] at e
  have b : σ a + c * σ r * σ (1 + x) = 1 + c * σ r * σ x := by
    calc
      _ = σ a * (1 + c * (σ r / σ a * σ (1 + x))) := by
        rw [mul_add, mul_one, mul_left_comm (σ a) c, ← mul_assoc (σ a),
          mul_div_cancel₀ _ ha', mul_assoc]
      _ = σ a * ((σ a)⁻¹ * (1 + c * (σ r * σ x))) := congrArg (σ a * ·) e
      _ = _ := by rw [mul_inv_cancel_left₀ ha', mul_assoc]
  rw [one_mul, ← sub_eq_iff_eq_add, eq_div_iff (mul_ne_zero hc hr')]
  linear_combination b

/-- The three normalized ratios on a pencil satisfy a product relation.
In the first coordinate x, the second ratio is 1/(1+x). Preserving this
test away from finitely many values forces an actual field isomorphism,
including when the characteristic is two. -/
theorem exists_fieldEquiv_of_cofinite_cycle (f : K ≃ L) (g h : K → L)
    (hg : ∀ᶠ y in cofinite, g y ≠ 0)
    (hchart : ∀ᶠ x in cofinite, g ((1 + x)⁻¹) = (1 + f x)⁻¹)
    (hp : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, f x * g y = h (x * y)) :
    ∃ σ : K ≃+* L, ∀ᶠ x in cofinite, f x = σ x := by
  obtain ⟨σ, c, hc, hf, hs⟩ := exists_mulEquiv_of_cofinite_product f g h hg hp
  obtain ⟨a, ha, ha'⟩ := ((eventually_cofinite_ne (0 : K)).and
    (eventually_cofinite_ne (1 : K))).exists
  let r := 1 - a
  have hr : r ≠ 0 := sub_ne_zero.mpr ha'.symm
  have hi : Function.Injective (fun x : K => r * x) := fun _ _ h => mul_left_cancel₀ hr h
  have hj : Function.Injective (fun x : K => r / a * (1 + x)) :=
    fun _ _ h => add_left_cancel (mul_left_cancel₀ (div_ne_zero hr ha) h)
  have hk : Function.Injective (fun x : K => (1 + r * x)⁻¹) :=
    fun _ _ h => hi (add_left_cancel (inv_injective h))
  have he : ∀ᶠ x in cofinite, σ (1 + x) = (1 - σ a) / (c * σ r) + 1 * σ x := by
    filter_upwards [hi.tendsto_cofinite.eventually (hchart.and hf),
      hj.tendsto_cofinite.eventually (hchart.and hf), hk.tendsto_cofinite.eventually (hs a ha)]
      with x hx hy hz
    change g (a * (1 + r * x)⁻¹) = σ a * g ((1 + r * x)⁻¹) at hz
    rw [dilated_chart ha (show r = 1 - a from rfl), hy.1, hx.1, hy.2, hx.2] at hz
    exact chart_scaling_eq σ ha hc hr x hz
  have hadd := AnabelianGeometry.FunctionField.map_add_of_eventually_one_add_affine
    σ ((1 - σ a) / (c * σ r)) 1 he
  let τ := MulEquiv.toRingEquiv σ hadd
  obtain ⟨x, hx⟩ := he.exists
  rw [hadd, map_one, one_mul] at hx
  have heq := (div_eq_iff (mul_ne_zero hc ((map_ne_zero σ).mpr hr))).mp
    (add_right_cancel hx.symm)
  have hr' : σ r = 1 - σ a := by
    change τ (1 - a) = 1 - τ a
    rw [map_sub, map_one]
  have hc' : c = 1 := by
    apply mul_right_cancel₀ ((map_ne_zero σ).mpr hr)
    rw [one_mul, ← hr'] at heq
    exact heq.symm.trans (one_mul _).symm
  refine ⟨τ, ?_⟩
  filter_upwards [hf] with x hx
  change f x = σ x
  rw [hx, hc', one_mul]

end AnabelianGeometry.FiniteField
