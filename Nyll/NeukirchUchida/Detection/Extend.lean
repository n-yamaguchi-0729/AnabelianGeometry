/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Detection.Class
public import Nyll.NeukirchUchida.Detection.Near
public import Nyll.ProCGroups.ProC.Quotients.LeftQuotientProjectionSections

/-!
# Extending continuous cochains

Use a continuous section of the coset space to extend functions.
The cocycle identity takes values in a discrete group, so it still
holds on a sufficiently small open subgroup.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Nyll.NeukirchUchida.Detection

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem exists_retraction {D : Subgroup G} (hD : IsClosed (D : Set G)) :
    ∃ r : G → D, Continuous r ∧ ∀ x : D, r x = x := by
  obtain ⟨s, hs, hr, he⟩ :=
    ProCGroups.ProC.exists_continuousSection_quotientMk_of_isClosed D hD
  let q : G → G ⧸ D := QuotientGroup.mk
  let r (x : G) : D := ⟨(s (q x))⁻¹ * x, QuotientGroup.eq.mp (hr (q x))⟩
  have hq : Continuous q := QuotientGroup.continuous_mk
  refine ⟨r, ((hs.comp hq).inv.mul continuous_id).subtype_mk _, fun x ↦ ?_⟩
  have hx : q x = q 1 := QuotientGroup.eq.mpr (by simp only [mul_one, inv_mem_iff,
    SetLike.coe_mem])
  apply Subtype.ext
  change (s (q x))⁻¹ * x.val = x.val
  rw [hx, show s (q 1) = 1 from he, inv_one, one_mul]

variable {D : Subgroup G} {p : ℕ}

theorem Cocycle.extend (hD : IsClosed (D : Set G)) {c : D → D → ZMod p} (hc : Cocycle c) :
    ∃ C : G → G → ZMod p, Continuous (Function.uncurry C) ∧ (∀ x y : D, C x y = c x y) ∧
      ∃ V : OpenSubgroup G, D ≤ V.toSubgroup ∧ Cocycle (fun x y : V ↦ C x y) := by
  obtain ⟨r, hr, he⟩ := exists_retraction hD
  let C (x y : G) := c (r x) (r y)
  have ht : Continuous (Function.uncurry C) := hc.1.comp (hr.prodMap hr)
  have hct {f g : G × G × G → G}
      (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ C (f x) (g x)) :=
    ht.comp (hf.prodMk hg)
  have he' (x y : D) : C x y = c x y := by simp only [he, C]
  let f (t : G × G × G) := C t.1 t.2.1 + C (t.1 * t.2.1) t.2.2
  let g (t : G × G × G) := C t.2.1 t.2.2 + C t.1 (t.2.1 * t.2.2)
  have hf : Continuous f := (hct continuous_fst continuous_snd.fst).add
    (hct (continuous_fst.mul continuous_snd.fst) continuous_snd.snd)
  have hg : Continuous g := (hct continuous_snd.fst continuous_snd.snd).add
    (hct continuous_fst (continuous_snd.fst.mul continuous_snd.snd))
  have hs : IsOpen {t | f t = g t} :=
    (isOpen_discrete (Set.diagonal (ZMod p))).preimage (hf.prodMk hg)
  have hon : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, f (x, y, z) = g (x, y, z) := by
    intro x hx y hy z hz
    have h := hc.2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
    simp only [← he', Subgroup.coe_mul] at h
    exact h
  obtain ⟨V, hV, h⟩ := open_triple hD hs hon
  exact ⟨C, ht, he', V, hV, ht.comp (continuous_subtypeVal.prodMap continuous_subtypeVal),
    fun x y z ↦ h x x.property y y.property z z.property⟩

/-- If every convergent choice of elements of a family of subgroups has
limit in `D`, obstructions on the family persist on `D`. -/
theorem not_boundary_of_limits {ι : Type*} (l : Ultrafilter ι) (V : ι → Subgroup G)
    (hD : IsClosed (D : Set G))
    (hlim : ∀ f : ι → G, (∀ i, f i ∈ V i) → ∀ x, Tendsto f (l : Filter ι) (𝓝 x) → x ∈ D)
    {c : G → G → ZMod p} (hc : Continuous (Function.uncurry c))
    (hn : ∀ i, ¬ Boundary (fun x y : V i ↦ c x y)) :
    ¬ Boundary (fun x y : D ↦ c x y) := by
  rintro ⟨b, hb, he⟩
  obtain ⟨r, hr, hr'⟩ := exists_retraction hD
  let d := b ∘ r
  have hd := hb.comp hr
  have hbad (i : ι) : ∃ x ∈ V i, ∃ y ∈ V i, c x y ≠ d x + d y - d (x * y) := by
    by_contra! h
    exact hn i ⟨fun x ↦ d x, hd.comp continuous_subtypeVal,
      fun x y ↦ h x x.property y y.property⟩
  choose f hf g hg hfg using hbad
  obtain ⟨x, hx, tx⟩ : ∃ x ∈ D, Tendsto f (l : Filter ι) (𝓝 x) :=
    ⟨_, hlim f hf _ (l.map f).le_nhds_lim, (l.map f).le_nhds_lim⟩
  obtain ⟨y, hy, ty⟩ : ∃ y ∈ D, Tendsto g (l : Filter ι) (𝓝 y) :=
    ⟨_, hlim g hg _ (l.map g).le_nhds_lim, (l.map g).le_nhds_lim⟩
  have he' : c x y = d x + d y - d (x * y) := by
    have he'' (u v : D) : c u v = d u + d v - d (u * v : D) := by
      simp only [d, Function.comp_apply, hr', he]
    exact he'' ⟨x, hx⟩ ⟨y, hy⟩
  have hs : IsOpen {t : G × G | c t.1 t.2 = d t.1 + d t.2 - d (t.1 * t.2)} :=
    (isOpen_discrete (Set.diagonal (ZMod p))).preimage
      (hc.prodMk (((hd.comp continuous_fst).add (hd.comp continuous_snd)).sub
        (hd.comp continuous_mul)))
  obtain ⟨i, hi⟩ := ((tx.prodMk_nhds ty).eventually (hs.mem_nhds he')).exists
  exact hfg i hi

end Nyll.NeukirchUchida.Detection
