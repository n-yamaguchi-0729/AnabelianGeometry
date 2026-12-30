/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.RescalingLimit
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Equivariant additive reconstruction on a finite level -/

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

variable {R S : Type*} [NontriviallyNormedField R] [Field S] [Algebra R K] [Algebra S L]

include hθ in
/-- The full principal-unit filtration and its action already give a
normalized isometry for addition. Use powers of an element of the base
field, so that the normalizations are fixed by every automorphism. -/
theorem additive_of_units (ψ : Gal(K/R) ≃* Gal(L/S))
    (hc : Continuous (algebraMap R K))
    (ha : ∀ (g : Gal(K/R)) (x y : 𝒪[K]ˣ), ((y : 𝒪[K]) : K) = g x →
      ((θ y : 𝒪[L]) : L) = ψ g (θ x)) :
    ∃ e : K ≃+ L, e 1 = 1 ∧ (∀ x, v L (e x) = v K x) ∧
      ∀ (g : Gal(K/R)) (x : K), e (g x) = ψ g (e x) := by
  obtain ⟨a, ha₀, ha₁⟩ := NormedField.exists_norm_lt_one R
  obtain ⟨u, hu⟩ := (exists_ultrafilter_iff (f := atTop (α := ℕ))).mpr inferInstance
  let t := fun n : ℕ ↦ algebraMap R K (a ^ n)
  have ht : Tendsto t (u : Filter ℕ) (𝓝 0) := by
    have he := (hc.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha₁)
    rw [map_zero] at he
    exact he.mono_left hu
  have hne (n : ℕ) : t n ≠ 0 :=
    (map_ne_zero _).mpr (pow_ne_zero n (norm_pos_iff.mp ha₀))
  obtain ⟨e, he, hv, hlim⟩ := unitRescale_limit θ hθ u ht (Eventually.of_forall hne)
  refine ⟨e, he, hv, fun g x ↦ ?_⟩
  have hg := ((continuous_equiv (ψ g).toRingEquiv).tendsto (e x)).comp (hlim x)
  apply tendsto_nhds_unique_of_eventuallyEq (hlim (g x)) hg
  filter_upwards [eventually_small ht, eventually_mul_small ht
    (tendsto_const_nhds (x := x))] with i hi hx
  have h₁ : unitShift θ (g (t i * x)) = ψ g (unitShift θ (t i * x)) :=
    unitShift_action θ g.toRingEquiv (ψ g).toRingEquiv (ha g) hx
  have h₂ : unitShift θ (g (t i)) = ψ g (unitShift θ (t i)) :=
    unitShift_action θ g.toRingEquiv (ψ g).toRingEquiv (ha g) hi
  have he' : g (t i) = t i := g.commutes _
  rw [map_mul, he'] at h₁
  rw [he'] at h₂
  change unitRescale θ (t i) (g x) = ψ g (unitRescale θ (t i) x)
  rw [unitRescale, unitRescale, map_div₀, h₁, ← h₂]

end Nyll.NeukirchUchida.Local
