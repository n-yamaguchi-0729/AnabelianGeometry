/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Separation.Regular

/-!
# Approximating a closed subgroup by open subgroups

Adjoin a shrinking open subgroup to the given subgroup. Any limit of
points of the resulting neighbourhoods lies in the original subgroup.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Nyll.NeukirchUchida.Detection

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- A directed approximation to `D` from above. -/
def near (D : Subgroup G) (U : OpenSubgroup G) : OpenSubgroup G :=
  ⟨D ⊔ U.toSubgroup, Subgroup.isOpen_mono le_sup_right U.isOpen⟩

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem le_near (D : Subgroup G) (U : OpenSubgroup G) : D ≤ (near D U).toSubgroup :=
  le_sup_left

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem near_le {D : Subgroup G} {V : OpenSubgroup G} (h : D ≤ V.toSubgroup) :
    ∀ᶠ U : OpenSubgroup G in atBot, near D U ≤ V := by
  filter_upwards [eventually_le_atBot V] with U hU
  change D ⊔ U.toSubgroup ≤ V.toSubgroup
  exact sup_le h (show U.toSubgroup ≤ V.toSubgroup from hU)

theorem limit_mem {D : Subgroup G} (hD : IsClosed (D : Set G))
    {l : Filter (OpenSubgroup G)} [l.NeBot] (hl : l ≤ atBot)
    {f : OpenSubgroup G → G} {x : G} (hx : Tendsto f l (𝓝 x))
    (hf : ∀ᶠ U in l, f U ∈ near D U) : x ∈ D := by
  have he := ProfiniteGrp.closedSubgroup_eq_sInf_open (⟨D, hD⟩ : ClosedSubgroup G)
  change x ∈ (⟨D, hD⟩ : ClosedSubgroup G).toSubgroup
  rw [he]
  refine Subgroup.mem_sInf.mpr ?_
  rintro V ⟨hV, hDV⟩
  let W : OpenSubgroup G := ⟨V, hV⟩
  apply W.isClosed.mem_of_tendsto hx
  filter_upwards [hf, (near_le (D := D) (V := W) hDV).filter_mono hl]
    with U hU hUW using hUW hU

theorem exists_limit_mem {D : Subgroup G} (hD : IsClosed (D : Set G))
    {l : Ultrafilter (OpenSubgroup G)} (hl : (l : Filter (OpenSubgroup G)) ≤ atBot)
    {f : OpenSubgroup G → G} (hf : ∀ᶠ U in (l : Filter (OpenSubgroup G)), f U ∈ near D U) :
    ∃ x ∈ D, Tendsto f (l : Filter (OpenSubgroup G)) (𝓝 x) := by
  have hx : Tendsto f (l : Filter (OpenSubgroup G)) (𝓝 (l.map f).lim) :=
    (l.map f).le_nhds_lim
  exact ⟨_, limit_mem hD hl hx hf, hx⟩

/-- An open relation true on triples from a closed subgroup remains true
on all triples in a single open subgroup containing it. -/
theorem open_triple {D : Subgroup G} (hD : IsClosed (D : Set G))
    {s : Set (G × G × G)} (hs : IsOpen s)
    (h : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, (x, y, z) ∈ s) :
    ∃ V : OpenSubgroup G, D ≤ V.toSubgroup ∧
      ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, (x, y, z) ∈ s := by
  by_contra! hn
  choose a ha b hb c hc hbad using fun U ↦ hn (near D U) (le_near D U)
  let l := Ultrafilter.of (atBot : Filter (OpenSubgroup G))
  have hl : (l : Filter (OpenSubgroup G)) ≤ atBot := Ultrafilter.of_le _
  obtain ⟨x, hx, tx⟩ := exists_limit_mem hD hl (f := a) (Eventually.of_forall ha)
  obtain ⟨y, hy, ty⟩ := exists_limit_mem hD hl (f := b) (Eventually.of_forall hb)
  obtain ⟨z, hz, tz⟩ := exists_limit_mem hD hl (f := c) (Eventually.of_forall hc)
  have ht := tx.prodMk_nhds (ty.prodMk_nhds tz)
  obtain ⟨U, hU⟩ := (ht.eventually (hs.mem_nhds (h x hx y hy z hz))).exists
  exact hbad U hU

end Nyll.NeukirchUchida.Detection
