/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Compact

/-! # Convergence and normalized valuations -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

open Filter WithZero
open scoped Topology

local notation "v" => localIntegerValuation

variable {ι : Type*} {l : Filter ι}

/-- The open unit ball is eventually reached by any net tending to zero. -/
theorem eventually_small {x : ι → K} (hx : Tendsto x l (𝓝 0)) :
    ∀ᶠ i in l, v K (x i) < 1 := by
  simpa only [sub_zero] using tendsto_normalized_iff.mp hx 1 one_ne_zero

/-- Convergence to zero depends only on the eventual normalized values. -/
theorem tendsto_zero_of_values {x : ι → K} {y : ι → L} (hx : Tendsto x l (𝓝 0))
    (h : ∀ᶠ i in l, v L (y i) = v K (x i)) : Tendsto y l (𝓝 0) := by
  rw [tendsto_normalized_iff] at hx ⊢
  intro b hb
  filter_upwards [h, hx b hb] with i hi hxi
  rwa [sub_zero, hi, ← sub_zero (x i)]

/-- A sphere of fixed normalized value is closed. -/
theorem value_of_limit [l.NeBot] {x : ι → K} {a : K} {b : ℤᵐ⁰}
    (hx : Tendsto x l (𝓝 a)) (h : ∀ᶠ i in l, v K (x i) = b) : v K a = b := by
  by_cases hb : b = 0
  · subst b
    have he : x =ᶠ[l] fun _ ↦ 0 := h.mono fun i hi ↦ (v K).zero_iff.mp hi
    rw [tendsto_nhds_unique_of_eventuallyEq hx tendsto_const_nhds he, map_zero]
  obtain ⟨i, hi, hv⟩ := (h.and (tendsto_normalized_iff.mp hx b hb)).exists
  have ht := (v K).map_sub_eq_of_lt_left (hv.trans_eq hi.symm)
  rwa [sub_sub_cancel, hi] at ht

/-- When the distance of two moving images is prescribed by that of
the inputs, it suffices to compute the limit at a constant input. -/
theorem tendsto_of_distance {x : ι → K} {a : K} {y z : ι → L} {b : L}
    (hx : Tendsto x l (𝓝 a)) (hz : Tendsto z l (𝓝 b))
    (h : ∀ᶠ i in l, v L (y i - z i) = v K (x i - a)) : Tendsto y l (𝓝 b) := by
  have hd : Tendsto (fun i ↦ x i - a) l (𝓝 0) := by
    simpa only [sub_self] using hx.sub (tendsto_const_nhds (x := a))
  have he := tendsto_zero_of_values (y := fun i ↦ y i - z i) hd h
  simpa only [sub_add_cancel, zero_add] using he.add hz

end Nyll.NeukirchUchida.Local
