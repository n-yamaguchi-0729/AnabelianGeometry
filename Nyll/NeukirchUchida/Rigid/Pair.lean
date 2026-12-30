/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Generators

/-!
# A test for two pro-2 generators

The test is intrinsic to a topological group and makes no reference to any field.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Rigid

open Nyll.NeukirchUchida.Cyclotomic

variable {G T : Type*} [Group G] [Group T] [TopologicalSpace G] [TopologicalSpace T]
    {σ τ : G}

/-- A generating pair of pro-2 elements satisfying a power relation congruent
to commutation modulo four. Neither generator alone suffices. -/
structure Pair (σ τ : G) : Prop where
  /-- The pair topologically generates the group. -/
  generate : Generate σ τ
  /-- The first generator has pro-2 order. -/
  left : IsPElement 2 σ
  /-- The second generator has pro-2 order. -/
  right : IsPElement 2 τ
  /-- Profinitely, the first conjugates the second to a power one modulo four. -/
  power : PowerCongruence σ τ 1 4
  /-- The first generator lies outside a subgroup containing the second. -/
  separateLeft : ∃ U : OpenSubgroup G, σ ∉ U ∧ τ ∈ U
  /-- The second generator lies outside a subgroup containing the first. -/
  separateRight : ∃ U : OpenSubgroup G, τ ∉ U ∧ σ ∈ U

private theorem separate_map (e : G ≃ₜ* T) (h : ∃ U : OpenSubgroup G, σ ∉ U ∧ τ ∈ U) :
    ∃ V : OpenSubgroup T, e σ ∉ V ∧ e τ ∈ V := by
  obtain ⟨U, hs, ht⟩ := h
  refine ⟨U.comap e.symm.toMulEquiv.toMonoidHom e.symm.continuous, ?_, ?_⟩
  · change e.symm (e σ) ∉ U
    rwa [e.symm_apply_apply]
  · change e.symm (e τ) ∈ U
    rwa [e.symm_apply_apply]

/-- The pair test survives isomorphisms. -/
theorem Pair.map (h : Pair σ τ) (e : G ≃ₜ* T) : Pair (e σ) (e τ) := by
  refine ⟨?_, h.left.map e, h.right.map e, h.power.map e, ?_, ?_⟩
  · intro U hs ht
    let V := U.comap e.toMulEquiv.toMonoidHom e.continuous
    have hv := h.generate V hs ht
    apply top_unique
    rintro t -
    obtain ⟨g, rfl⟩ := e.surjective t
    change g ∈ V.toSubgroup
    rw [hv]
    exact Subgroup.mem_top _
  · exact separate_map e h.separateLeft
  · exact separate_map e h.separateRight

end Nyll.NeukirchUchida.Rigid
