/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.UnitDistance
public import Nyll.NeukirchUchida.Local.IsometryLimit

/-! # Rescaling the local unit isometry -/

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

open Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {t : ι → K}

/-- Normalize both coordinates so that one is fixed. -/
def unitRescale (θ : 𝒪[K]ˣ ≃* 𝒪[L]ˣ) (t x : K) : L :=
  unitShift θ (t * x) / unitShift θ t

include hθ in
/-- A nonzero small displacement remains nonzero. -/
theorem unitShift_ne {z : K} (hz : v K z < 1) (hne : z ≠ 0) : unitShift θ z ≠ 0 := by
  apply (v L).ne_zero_iff.mp
  rw [unitShift_value θ hθ hz]
  exact (v K).ne_zero_iff.mpr hne

include hθ in
/-- The renormalized inverse exactly inverts each map on its domain. -/
theorem unitRescale_inverse {a x : K} (ha : v K a < 1) (hne : a ≠ 0)
    (hx : v K (a * x) < 1) :
    unitRescale θ.symm (unitShift θ a) (unitRescale θ a x) = x := by
  rw [unitRescale, unitRescale, mul_div_cancel₀ _ (unitShift_ne θ hθ ha hne),
    unitShift_symm θ hx, unitShift_symm θ ha, mul_div_cancel_left₀ _ hne]

include hθ in
/-- The map on displacements is continuous at zero. -/
theorem unitShift_tendsto (ht : Tendsto t l (𝓝 0)) :
    Tendsto (fun i ↦ unitShift θ (t i)) l (𝓝 0) :=
  tendsto_zero_of_values ht ((eventually_small ht).mono fun _ ↦ unitShift_value θ hθ)

/-- A scale tending to zero sends each convergent net into the open unit ball. -/
theorem eventually_mul_small {x : ι → K} {a : K} (ht : Tendsto t l (𝓝 0))
    (hx : Tendsto x l (𝓝 a)) : ∀ᶠ i in l, v K (t i * x i) < 1 :=
  eventually_small (by simpa only [zero_mul] using ht.mul hx)

include hθ in
/-- On expanding balls the normalized maps are isometric. -/
theorem unitRescale_isometry (ht : Tendsto t l (𝓝 0)) (hne : ∀ᶠ i in l, t i ≠ 0) :
    AsymptoticIsometry l (fun i ↦ unitRescale θ (t i)) where
  value x := by
    filter_upwards [eventually_small ht, hne, eventually_mul_small ht
      (tendsto_const_nhds (x := x))] with i hi hti hx
    rw [unitRescale, Valuation.map_div, unitShift_value θ hθ hx, unitShift_value θ hθ hi,
      map_mul, mul_div_cancel_left₀ _ ((v K).ne_zero_iff.mpr hti)]
  dist {x a} hx := by
    filter_upwards [eventually_small ht, hne, eventually_mul_small ht hx,
      eventually_mul_small ht (tendsto_const_nhds (x := a))] with i hi hti hxi ha
    rw [unitRescale, unitRescale, div_sub_div_same, Valuation.map_div,
      unitShift_dist θ hθ hxi ha, unitShift_value θ hθ hi, ← mul_sub, map_mul,
      mul_div_cancel_left₀ _ ((v K).ne_zero_iff.mpr hti)]

end Nyll.NeukirchUchida.Local
