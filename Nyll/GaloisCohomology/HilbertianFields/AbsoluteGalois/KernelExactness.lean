/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuotientDescent
public import Mathlib.Algebra.Exact.Basic

/-!
# Recognizing both ends of an exact sequence

The left term can be given by an embedding instead of a subgroup.
An isomorphism preserving its image then restricts uniquely to an
isomorphism on the left, without choosing splittings of the projections.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups.FiniteGeneration

variable {D E G H Q : Type*} [Group D] [TopologicalSpace D]
  [Group E] [TopologicalSpace E] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]

/-- Exactness identifies the geometric kernel as a continuous image of
the left term, so it inherits topological finite generation. -/
theorem finitelyGenerated_ker_of_exact [IsTopologicalGroup D] [IsTopologicalGroup G]
    (i : D →ₜ* G) (π : G →ₜ* Q) (he : Function.MulExact i π)
    (hD : TopologicallyFinitelyGenerated D) : TopologicallyFinitelyGenerated π.toMonoidHom.ker := by
  rw [MonoidHom.mulExact_iff.mp
    (show Function.MulExact i.toMonoidHom π.toMonoidHom from he)]
  let f : D →ₜ* i.toMonoidHom.range :=
    ⟨i.toMonoidHom.rangeRestrict, i.continuous.subtype_mk _⟩
  exact topologicallyFinitelyGenerated_of_continuousSurjective f
    i.toMonoidHom.rangeRestrict_surjective hD

/-- An isomorphism identifying the images of two embeddings induces a
unique isomorphism on the embedded groups. -/
theorem existsUnique_equiv_of_map_range_eq (i : D →ₜ* G) (j : E →ₜ* H)
    (hi : Topology.IsEmbedding i) (hj : Topology.IsEmbedding j) (e : G ≃ₜ* H)
    (he : i.toMonoidHom.range.map e.toMulEquiv.toMonoidHom = j.toMonoidHom.range) :
    ∃! φ : D ≃ₜ* E, ∀ x, j (φ x) = e (i x) := by
  have hm : ∀ x, ∃ y, j y = e (i x) := fun x ↦ he.le ⟨i x, ⟨x, rfl⟩, rfl⟩
  choose f hf using hm
  have hfi : Function.Injective f := by
    intro x y h
    apply hi.injective
    apply e.injective
    rw [← hf, ← hf, h]
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := he.ge ⟨y, rfl⟩
    exact ⟨x, hj.injective ((hf x).trans hx)⟩
  let a : D ≃* E :=
    { Equiv.ofBijective f ⟨hfi, hfs⟩ with
      map_mul' := fun x y ↦ hj.injective (by
        change j (f (x * y)) = j (f x * f y)
        rw [hf, map_mul, map_mul, map_mul, hf, hf]) }
  have hc : Continuous a := by
    rw [hj.continuous_iff]
    exact (show j ∘ a = e ∘ i from funext hf).symm ▸ e.continuous.comp i.continuous
  have hci : Continuous a.symm := by
    rw [hi.continuous_iff]
    have hh : i ∘ a.symm = e.symm ∘ j := by
      funext y
      apply e.injective
      have h : j (a (a.symm y)) = e (i (a.symm y)) := hf _
      rw [a.apply_symm_apply] at h
      exact h.symm.trans (e.apply_symm_apply _).symm
    rw [hh]
    exact e.symm.continuous.comp j.continuous
  refine ⟨⟨a, hc, hci⟩, hf, ?_⟩
  intro ψ hψ
  apply ContinuousMulEquiv.ext
  intro x
  exact hj.injective ((hψ x).trans (hf x).symm)

end HilbertianFields
