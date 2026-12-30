/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.ProP
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# The Frattini test in pro-p groups

A closed subgroup of a pro-p group which is contained in no open subgroup
of index p is the whole group.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Nyll.NeukirchUchida.Cyclotomic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] {p : ℕ} [Fact p.Prime]

/-- Open subgroups of index p suffice to test whether a closed subgroup
of a pro-p group is proper. -/
theorem exists_index_prime (hp : ∀ g : G, IsPElement p g) {D : Subgroup G}
    (hc : IsClosed (D : Set G)) (hd : D ≠ ⊤) :
    ∃ J : OpenSubgroup G, D ≤ J.toSubgroup ∧ J.toSubgroup.index = p := by
  have he : ∃ U : OpenSubgroup G, D ≤ U.toSubgroup ∧ U.toSubgroup ≠ ⊤ := by
    by_contra! h
    apply hd
    apply top_unique
    change ⊤ ≤ (⟨D, hc⟩ : ClosedSubgroup G).toSubgroup
    rw [ProfiniteGrp.closedSubgroup_eq_sInf_open]
    rintro g -
    apply Subgroup.mem_sInf.mpr
    rintro V ⟨ho, hl⟩
    rw [show V = ⊤ from h ⟨V, ho⟩ hl]
    exact Subgroup.mem_top _
  obtain ⟨U, hu, hn⟩ := he
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
  let π := QuotientGroup.mk' N.toSubgroup
  have hker : π.ker ≤ U.toSubgroup := by
    rw [show π.ker = N.toSubgroup from QuotientGroup.ker_mk' _]
    exact hN
  have hne : U.toSubgroup.map π ≠ ⊤ := by
    intro ht
    apply hn
    rw [← Subgroup.comap_map_eq_self hker, ht, Subgroup.comap_top]
  have hQ : IsPGroup p (G ⧸ N.toSubgroup) := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup x
    obtain ⟨i, hi⟩ := hp g N.toOpenSubgroup
    exact ⟨i, by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hi⟩
  have := hQ.isNilpotent
  obtain ⟨M, hm, hle⟩ := (eq_top_or_exists_le_coatom (U.toSubgroup.map π)).resolve_left hne
  have hl := Subgroup.map_le_iff_le_comap.mp hle
  refine ⟨⟨M.comap π, Subgroup.isOpen_mono hl U.isOpen⟩, hu.trans hl, ?_⟩
  exact (M.index_comap_of_surjective (QuotientGroup.mk'_surjective N.toSubgroup)).trans
    (hQ.isCoatom_iff_index_eq_prime.mp hm)

end Nyll.NeukirchUchida.Rigid
