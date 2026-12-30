/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Convergence

/-! # Limits of isometries on expanding balls -/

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

/-- The maps fix the origin in the limit and are isometric on any
convergent net paired with its limit. -/
structure AsymptoticIsometry (l : Filter ι) (f : ι → K → L) : Prop where
  /-- Every fixed argument eventually has the required value. -/
  value : ∀ x : K, ∀ᶠ i in l, v L (f i x) = v K x
  /-- Distances to fixed limits are eventually preserved. -/
  dist : ∀ {x : ι → K} {a : K}, Tendsto x l (𝓝 a) →
    ∀ᶠ i in l, v L (f i (x i) - f i a) = v K (x i - a)

variable {u : Ultrafilter ι} {f : ι → K → L} {g : ι → L → K}

/-- Pointwise bounds give compactness, and taking limits preserves the value. -/
theorem AsymptoticIsometry.limit (h : AsymptoticIsometry (u : Filter ι) f)
    (x : K) : ∃ y : L, v L y = v K x ∧ Tendsto (fun i ↦ f i x) (u : Filter ι) (𝓝 y) := by
  have hv := h.value x
  obtain ⟨y, hy⟩ := exists_bounded_limit u (fun i ↦ f i x) (v K x) (hv.mono fun _ hi ↦ hi.le)
  exact ⟨y, value_of_limit hy hv, hy⟩

/-- Convergence for varying arguments. -/
theorem AsymptoticIsometry.apply_limit (h : AsymptoticIsometry l f)
    {x : ι → K} {a : K} {b : L} (hx : Tendsto x l (𝓝 a))
    (hf : Tendsto (fun i ↦ f i a) l (𝓝 b)) :
    Tendsto (fun i ↦ f i (x i)) l (𝓝 b) :=
  tendsto_of_distance hx hf (h.dist hx)

/-- Inverses on expanding balls suffice to produce an actual bijection. -/
theorem isometric_limit (hf : AsymptoticIsometry (u : Filter ι) f)
    (hg : AsymptoticIsometry (u : Filter ι) g)
    (hgf : ∀ x, ∀ᶠ i in (u : Filter ι), g i (f i x) = x)
    (hfg : ∀ y, ∀ᶠ i in (u : Filter ι), f i (g i y) = y) :
    ∃ e : K ≃ L, (∀ x, v L (e x) = v K x) ∧
      ∀ x, Tendsto (fun i ↦ f i x) (u : Filter ι) (𝓝 (e x)) := by
  choose a ha h₁ using hf.limit
  choose b _ h₂ using hg.limit
  have hx (x : K) : b (a x) = x :=
    tendsto_nhds_unique_of_eventuallyEq (hg.apply_limit (h₁ x) (h₂ (a x)))
      tendsto_const_nhds (hgf x)
  have hy (y : L) : a (b y) = y :=
    tendsto_nhds_unique_of_eventuallyEq (hf.apply_limit (h₂ y) (h₁ (b y)))
      tendsto_const_nhds (hfg y)
  exact ⟨⟨a, b, hx, hy⟩, ha, h₁⟩

end Nyll.NeukirchUchida.Local
