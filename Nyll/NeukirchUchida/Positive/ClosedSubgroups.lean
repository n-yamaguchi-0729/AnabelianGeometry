/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.SeparableGalois

/-! # Closed subgroups tested only on separable elements -/

public section

universe u

open IntermediateField

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]

/-- A closed subgroup of the automorphisms of an algebraic closure is
determined by the separable elements of its fixed field, even over an
imperfect base. -/
theorem mem_closed_iff_fixes_separable {H : Subgroup Gal(A/K)}
    (hc : IsClosed (H : Set Gal(A/K))) (g : Gal(A/K)) :
    g ∈ H ↔ ∀ x ∈ separableClosure K A, x ∈ fixedField H → g x = x := by
  refine ⟨fun hg x _ hx ↦ (mem_fixedField_iff _ _).mp hx g hg, fun h ↦ ?_⟩
  let e := separableGalois K A
  let J := H.map e.toMulEquiv.toMonoidHom
  have hj : IsClosed (J : Set Gal(separableClosure K A/K)) :=
    e.toHomeomorph.isClosedMap _ hc
  have hf : (fixedField J).fixingSubgroup = J :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨J, hj⟩
  have hm : e g ∈ J := by
    rw [← hf, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply Subtype.ext
    refine (separableGalois_apply K A g x).trans (h x x.property ?_)
    apply (mem_fixedField_iff _ _).mpr
    intro t ht
    exact (separableGalois_apply K A t x).symm.trans
      (congrArg Subtype.val ((mem_fixedField_iff _ _).mp hx (e t) ⟨t, ht, rfl⟩))
  obtain ⟨t, ht, ht'⟩ := hm
  exact (e.injective (show e t = e g from ht')) ▸ ht

end Nyll.NeukirchUchida.Positive
