/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.UnitCoordinates
public import Nyll.NeukirchUchida.Local.Valuation

/-! # Distances and multiplication in unit coordinates -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

local notation "v" => localIntegerValuation

variable (θ : 𝒪[K]ˣ ≃* 𝒪[L]ˣ)
    (hθ : ∀ (n : ℕ) (x : 𝒪[K]ˣ), x ∈ principalUnits K n ↔ θ x ∈ principalUnits L n)

private theorem unit_quotient (a b : 𝒪[K]ˣ) :
    v K ((((a / b : 𝒪[K]ˣ) : 𝒪[K]) : K) - 1) =
      v K (((a : 𝒪[K]) : K) - ((b : 𝒪[K]) : K)) := by
  rw [← integerUnitsToFieldUnits_apply, map_div, Units.val_div_eq_div_val,
    div_sub_one (Units.ne_zero _), Valuation.map_div, integerUnitsToFieldUnits_apply,
    integerUnitsToFieldUnits_apply, unit_value, div_one]

include hθ in
/-- Differences in the open ball are read off from quotients of units. -/
theorem unitShift_dist {x y : K} (hx : v K x < 1) (hy : v K y < 1) :
    v L (unitShift θ x - unitShift θ y) = v K (x - y) := by
  obtain ⟨a, ha⟩ := exists_unit_add hx
  obtain ⟨b, hb⟩ := exists_unit_add hy
  have h := displacement_eq θ hθ (a / b)
  rw [map_div, unit_quotient, unit_quotient, ha, hb, add_sub_add_left_eq_sub] at h
  rw [unitShift_eq θ a ha, unitShift_eq θ b hb, sub_sub_sub_cancel_right, h]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The multiplicative formal group law in these coordinates. -/
theorem unitShift_sum {x y : K} (hx : v K x < 1) (hy : v K y < 1) :
    unitShift θ (x + y + x * y) =
      unitShift θ x + unitShift θ y + unitShift θ x * unitShift θ y := by
  obtain ⟨a, ha⟩ := exists_unit_add hx
  obtain ⟨b, hb⟩ := exists_unit_add hy
  have hc : (((a * b : 𝒪[K]ˣ) : 𝒪[K]) : K) = 1 + (x + y + x * y) := by
    change ((a : 𝒪[K]) : K) * ((b : 𝒪[K]) : K) = _
    rw [ha, hb]
    ring
  rw [unitShift_eq θ a ha, unitShift_eq θ b hb, unitShift_eq θ (a * b) hc, map_mul]
  change ((θ a : 𝒪[L]) : L) * ((θ b : 𝒪[L]) : L) - 1 = _
  ring

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- Equivariance of the coordinates for compatible field automorphisms. -/
theorem unitShift_action (a : K ≃+* K) (b : L ≃+* L)
    (h : ∀ x y : 𝒪[K]ˣ, ((y : 𝒪[K]) : K) = a x → ((θ y : 𝒪[L]) : L) = b (θ x))
    {x : K} (hx : v K x < 1) :
    unitShift θ (a x) = b (unitShift θ x) := by
  obtain ⟨u, hu⟩ := exists_unit_add hx
  obtain ⟨w, hw⟩ := exists_unit_add (show v K (a x) < 1 by rw [valuation_equiv]; exact hx)
  rw [unitShift_eq θ u hu, unitShift_eq θ w hw, h u w (by rw [hw, hu, map_add, map_one]),
    map_sub, map_one]

end Nyll.NeukirchUchida.Local
