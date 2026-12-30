/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Valuation

/-! # Pointwise compactness of local field isomorphisms -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory Filter WithZero
open scoped Topology

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {ι : Type*}

/-- The normalized discrete valuation tests convergence at every point. -/
theorem tendsto_normalized_iff {l : Filter ι} {f : ι → K} {x : K} :
    Tendsto f l (𝓝 x) ↔ ∀ b : ℤᵐ⁰, b ≠ 0 → ∀ᶠ i in l,
      localIntegerValuation K (f i - x) < b := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  rw [(IsValuativeTopology.hasBasis_nhds' x).tendsto_right_iff]
  constructor
  · intro h b hb
    obtain ⟨c, rfl⟩ := e.surjective b
    have hc : c ≠ 0 := fun hz ↦ hb (by rw [hz, map_zero])
    exact (h c hc).mono fun i hi ↦ e.strictMono hi
  intro h c hc
  exact (h (e c) ((map_ne_zero e).mpr hc)).mono fun i hi ↦ e.toOrderIso.lt_iff_lt.mp hi

/-- Even with a varying isomorphism, convergence of the argument and
pointwise convergence at its limit imply convergence of the images. -/
theorem tendsto_apply {l : Filter ι} (e : ι → L ≃+* K)
    {f : ι → L} {x : L} {y : K} (hf : Tendsto f l (𝓝 x))
    (he : Tendsto (fun i ↦ e i x) l (𝓝 y)) :
    Tendsto (fun i ↦ e i (f i)) l (𝓝 y) := by
  rw [tendsto_normalized_iff] at hf he ⊢
  intro b hb
  filter_upwards [hf b hb, he b hb] with i h₁ h₂
  have h : localIntegerValuation K (e i (f i) - e i x) < b := by
    rw [← map_sub, valuation_equiv]
    exact h₁
  simpa only [sub_add_sub_cancel] using
    ((localIntegerValuation K).map_add (e i (f i) - e i x) (e i x - y)).trans_lt
      (max_lt h h₂)

/-- Automatic continuity holds for an abstract isomorphism of local fields. -/
theorem continuous_equiv (e : L ≃+* K) : Continuous e := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact tendsto_apply (fun _ ↦ e) tendsto_id (tendsto_const_nhds (x := e x))

/-- Any net whose normalized values are eventually bounded has a limit
along the given ultrafilter. -/
theorem exists_bounded_limit (u : Ultrafilter ι) (a : ι → K) (b : ℤᵐ⁰)
    (h : ∀ᶠ i in (u : Filter ι), localIntegerValuation K (a i) ≤ b) :
    ∃ y : K, Tendsto a (u : Filter ι) (𝓝 y) := by
  let d := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  obtain ⟨γ, hγ⟩ := d.surjective b
  have hv : ∀ᶠ i in (u : Filter ι), ValuativeRel.valuation K (a i) ≤ γ := by
    filter_upwards [h] with i hi
    exact d.toOrderIso.le_iff_le.mp (hi.trans hγ.ge)
  obtain ⟨y, -, hy⟩ := (IsNonarchimedeanLocalField.isCompact_closedBall K γ).ultrafilter_le_nhds'
    (u.map a) (Ultrafilter.mem_map.mpr hv)
  exact ⟨y, hy⟩

private theorem point_limit (u : Ultrafilter ι) (e : ι → L ≃+* K) (x : L) :
    ∃ y : K, Tendsto (fun i ↦ e i x) (u : Filter ι) (𝓝 y) := by
  exact exists_bounded_limit u _ (localIntegerValuation L x)
    (Filter.Eventually.of_forall fun i ↦ (valuation_equiv (e i) x).le)

/-- An ultralimit of field isomorphisms exists pointwise and is an
isomorphism. Compactness of the closed balls gives limits of both the
maps and the inverses. The common valuation modulus lets them compose. -/
theorem exists_limit (u : Ultrafilter ι) (e : ι → L ≃+* K) :
    ∃ f : L ≃+* K, ∀ x : L, Tendsto (fun i ↦ e i x) (u : Filter ι) (𝓝 (f x)) := by
  have := localFieldT2Space K
  have := localFieldT2Space L
  choose f hf using point_limit u e
  choose g hg using point_limit u (fun i ↦ (e i).symm)
  have hl (x : L) : g (f x) = x := by
    have h := tendsto_apply (fun i ↦ (e i).symm) (hf x) (hg (f x))
    simp only [RingEquiv.symm_apply_apply] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hr (y : K) : f (g y) = y := by
    have h := tendsto_apply e (hg y) (hf (g y))
    simp only [RingEquiv.apply_symm_apply] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  refine ⟨{ toFun := f, invFun := g, left_inv := hl, right_inv := hr,
            map_mul' := ?_, map_add' := ?_ }, hf⟩
  · intro x y
    apply tendsto_nhds_unique (hf (x * y))
    simpa only [map_mul] using (hf x).mul (hf y)
  intro x y
  apply tendsto_nhds_unique (hf (x + y))
  simpa only [map_add] using (hf x).add (hf y)

end Nyll.NeukirchUchida.Local
