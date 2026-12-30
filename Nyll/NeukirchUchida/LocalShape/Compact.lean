/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.LocalShape.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Passing the local subgroup test through finite quotients

The same element can be used for all open subgroups of index prime to the
residue characteristic by compactness. We insist that this element remain
nontrivial in a prescribed elementary abelian quotient.
-/

public section

namespace Nyll.NeukirchUchida.LocalShape

variable {p r : ℕ} {J D : Type*} [Group J] [Group D]

/-- Pull a simultaneous test on a quotient back to the original group. -/
theorem of_quotient (q : J →* D) (hq : Function.Surjective q)
    (f : J →* (Fin 3 → Multiplicative (ZMod p))) (hf : Function.Surjective f)
    (hk : q.ker ≤ f.ker)
    (h : ∀ f : D →* (Fin 3 → Multiplicative (ZMod p)), Function.Surjective f →
      p = r ∧ ∃ x : D, f x ≠ 1 ∧ ∀ U : Subgroup D, ¬p ∣ U.index → x ∈ U) :
    p = r ∧ ∃ x : J, f x ≠ 1 ∧ ∀ U : Subgroup J, q.ker ≤ U → ¬p ∣ U.index → x ∈ U := by
  obtain ⟨s, hs⟩ := hq.hasRightInverse
  let F := q.liftOfRightInverseAux s hs f hk
  have he (x : J) : F (q x) = f x := q.liftOfRightInverseAux_comp_apply s hs f hk x
  have hF : Function.Surjective F := fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨q x, he x⟩
  obtain ⟨hr, y, hy, hu⟩ := h F hF
  obtain ⟨x, rfl⟩ := hq y
  refine ⟨hr, x, by rwa [he] at hy, fun U hk' hn ↦ ?_⟩
  have hx : x ∈ (U.map q).comap q :=
    hu _ (fun hd ↦ hn (hd.trans (U.index_map_dvd hq)))
  rwa [Subgroup.comap_map_eq_self hk'] at hx

variable [TopologicalSpace J] [IsTopologicalGroup J] [CompactSpace J]

/-- Assemble all finite sets of tests, preserving nontriviality in the fixed
quotient. -/
theorem of_open_subgroups (f : J →ₜ* (Fin 3 → Multiplicative (ZMod p)))
    (h : ∀ V : OpenSubgroup J, p = r ∧ ∃ x : J, f x ≠ 1 ∧
      ∀ U : OpenSubgroup J, V ≤ U → ¬p ∣ U.toSubgroup.index → x ∈ U) :
    p = r ∧ ∃ x : J, f x ≠ 1 ∧ ∀ U : OpenSubgroup J, ¬p ∣ U.toSubgroup.index → x ∈ U := by
  classical
  let I := { U : OpenSubgroup J // ¬p ∣ U.toSubgroup.index }
  have hc : IsCompact {x : J | f x ≠ 1} :=
    ((isOpen_discrete ({1} : Set (Fin 3 → Multiplicative (ZMod p)))).preimage
      f.continuous).isClosed_compl.isCompact
  have hfin (s : Finset I) : ({x : J | f x ≠ 1} ∩ ⋂ i ∈ s, (i.val : Set J)).Nonempty := by
    obtain ⟨x, hx, hU⟩ := (h (s.inf Subtype.val)).2
    exact ⟨x, hx, Set.mem_iInter₂.mpr (fun i hi ↦ hU _ (Finset.inf_le hi) i.property)⟩
  obtain ⟨x, hx, hU⟩ := hc.inter_iInter_nonempty (fun i : I ↦ (i.val : Set J))
    (fun i ↦ i.val.isClosed) hfin
  exact ⟨(h ⊤).1, x, hx, fun U hu ↦ Set.mem_iInter.mp hU ⟨U, hu⟩⟩

end Nyll.NeukirchUchida.LocalShape
