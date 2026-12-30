/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rescale

/-! # Ultralimits of rescaled unit isometries -/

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

open Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {t : ι → K}

include hθ in
/-- Rescale the formal group law. Its nonlinear term now contains a
factor tending to zero. -/
theorem unitRescale_sum {a x y : K} (ha : v K a < 1) (hne : a ≠ 0)
    (hx : v K (a * x) < 1) (hy : v K (a * y) < 1) :
    unitRescale θ a (x + y + a * x * y) =
      unitRescale θ a x + unitRescale θ a y +
        unitShift θ a * unitRescale θ a x * unitRescale θ a y := by
  have hc := unitShift_ne θ hθ ha hne
  rw [unitRescale, unitRescale, unitRescale,
    show a * (x + y + a * x * y) = a * x + a * y + a * x * (a * y) by ring,
    unitShift_sum θ hx hy, mul_div_cancel₀ _ hc, ← mul_div_assoc, ← add_div, ← add_div]

include hθ in
/-- The quadratic error in multiplication disappears in the limit. -/
theorem unitRescale_add (ht : Tendsto t l (𝓝 0)) (hne : ∀ᶠ i in l, t i ≠ 0)
    [l.NeBot] {e : K → L} (he : ∀ x, Tendsto (fun i ↦ unitRescale θ (t i) x) l (𝓝 (e x)))
    (x y : K) : e (x + y) = e x + e y := by
  have ha : Tendsto (fun i ↦ x + y + t i * x * y) l (𝓝 (x + y)) := by
    simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := x + y)).add
      ((ht.mul (tendsto_const_nhds (x := x))).mul (tendsto_const_nhds (x := y)))
  have hb := (he x).add (he y) |>.add
    (((unitShift_tendsto θ hθ ht).mul (he x)).mul (he y))
  rw [zero_mul, zero_mul, add_zero] at hb
  refine tendsto_nhds_unique_of_eventuallyEq
    ((unitRescale_isometry θ hθ ht hne).apply_limit ha (he (x + y))) hb ?_
  filter_upwards [eventually_small ht, hne,
    eventually_mul_small ht (tendsto_const_nhds (x := x)),
    eventually_mul_small ht (tendsto_const_nhds (x := y))] with i hi hi' hx hy
  exact unitRescale_sum θ hθ hi hi' hx hy

include hθ in
/-- The limiting displacement map is additive, bijective, normalized
at one and preserves the discrete valuation. -/
theorem unitRescale_limit (u : Ultrafilter ι) (ht : Tendsto t (u : Filter ι) (𝓝 0))
    (hne : ∀ᶠ i in (u : Filter ι), t i ≠ 0) :
    ∃ e : K ≃+ L, e 1 = 1 ∧ (∀ x, v L (e x) = v K x) ∧
      ∀ x, Tendsto (fun i ↦ unitRescale θ (t i) x) (u : Filter ι) (𝓝 (e x)) := by
  let s := fun i ↦ unitShift θ (t i)
  have hs := unitShift_tendsto θ hθ ht
  have hs' : ∀ᶠ i in (u : Filter ι), s i ≠ 0 :=
    ((eventually_small ht).and hne).mono fun _ hi ↦ unitShift_ne θ hθ hi.1 hi.2
  have hsymm := filtered_symm θ hθ
  obtain ⟨e, hv, he⟩ := isometric_limit (unitRescale_isometry θ hθ ht hne)
    (unitRescale_isometry θ.symm hsymm hs hs') (by
      intro x
      filter_upwards [eventually_small ht, hne, eventually_mul_small ht
        (tendsto_const_nhds (x := x))] with i hi hi' hx
      exact unitRescale_inverse θ hθ hi hi' hx) (by
      intro y
      filter_upwards [eventually_small ht, eventually_small hs, hs', eventually_mul_small hs
        (tendsto_const_nhds (x := y))] with i hi hj hj' hy
      have h := unitRescale_inverse θ.symm hsymm hj hj' hy
      rw [unitShift_symm θ hi] at h
      exact h)
  refine ⟨⟨e, unitRescale_add θ hθ ht hne he⟩, ?_, hv, he⟩
  apply tendsto_nhds_unique_of_eventuallyEq (he 1) tendsto_const_nhds
  filter_upwards [hs'] with i hi
  exact (congrArg (fun x ↦ unitShift θ x / s i) (mul_one (t i))).trans (div_self hi)

end Nyll.NeukirchUchida.Local
