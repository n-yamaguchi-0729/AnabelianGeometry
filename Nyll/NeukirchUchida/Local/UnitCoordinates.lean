/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.UnitDepth

/-! # Coordinates at the identity of a filtered unit group -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

local notation "v" => localIntegerValuation

variable (θ : 𝒪[K]ˣ ≃* 𝒪[L]ˣ)
    (hθ : ∀ (n : ℕ) (x : 𝒪[K]ˣ), x ∈ principalUnits K n ↔ θ x ∈ principalUnits L n)

/-- Coordinates centred at one. The value outside the open unit ball
will never be used. -/
def unitShift (θ : 𝒪[K]ˣ ≃* 𝒪[L]ˣ) (x : K) : L := by
  classical
  exact if h : ∃ u : 𝒪[K]ˣ, ((u : 𝒪[K]) : K) = 1 + x then
    ((θ h.choose : 𝒪[L]) : L) - 1 else 0

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- Evaluation does not depend on the choice of unit representative. -/
theorem unitShift_eq {x : K} (u : 𝒪[K]ˣ) (hu : ((u : 𝒪[K]) : K) = 1 + x) :
    unitShift θ x = ((θ u : 𝒪[L]) : L) - 1 := by
  have h : ∃ u : 𝒪[K]ˣ, ((u : 𝒪[K]) : K) = 1 + x := ⟨_, hu⟩
  have he : h.choose = u := Units.ext (Subtype.ext (h.choose_spec.trans hu.symm))
  rw [unitShift, dite_eq_left h, he]

/-- A small displacement gives a genuine unit. -/
theorem exists_unit_add {x : K} (hx : v K x < 1) :
    ∃ u : 𝒪[K]ˣ, ((u : 𝒪[K]) : K) = 1 + x := by
  have hv := ((v K).map_add_eq_of_lt_left (hx.trans_eq (map_one (v K)).symm)).trans (map_one _)
  let a := Units.mk0 (1 + x) ((v K).ne_zero_iff.mp (hv.trans_ne one_ne_zero))
  have ha : a ∈ localBaseUnitSubgroup K := by
    rw [mem_localBaseUnitSubgroup_iff_valuation_eq_one]
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective
    rw [map_one]
    exact hv
  obtain ⟨u, hu⟩ := ha
  exact ⟨u, congrArg Units.val hu⟩

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- Reversing a filtered isomorphism reverses the coordinates. -/
theorem unitShift_symm {x : K} (hx : v K x < 1) :
    unitShift θ.symm (unitShift θ x) = x := by
  obtain ⟨u, hu⟩ := exists_unit_add hx
  rw [unitShift_eq θ u hu, unitShift_eq θ.symm (θ u) (by rw [add_sub_cancel]),
    θ.symm_apply_apply, hu, add_sub_cancel_left]

include hθ in
/-- Displacement is preserved, with the normalized value on each side. -/
theorem unitShift_value {x : K} (hx : v K x < 1) :
    v L (unitShift θ x) = v K x := by
  obtain ⟨u, hu⟩ := exists_unit_add hx
  rw [unitShift_eq θ u hu, displacement_eq θ hθ, hu, add_sub_cancel_left]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
include hθ in
/-- The inverse is filtered as well. -/
theorem filtered_symm (n : ℕ) (x : 𝒪[L]ˣ) :
    x ∈ principalUnits L n ↔ θ.symm x ∈ principalUnits K n := by
  rw [hθ, θ.apply_symm_apply]

end Nyll.NeukirchUchida.Local
