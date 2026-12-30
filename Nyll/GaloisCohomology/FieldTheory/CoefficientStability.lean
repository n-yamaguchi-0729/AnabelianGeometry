/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Stability of a closed coefficient field under coordinate translation -/

public section

namespace GaloisCohomology

open IntermediateField

variable {k X : Type*} [Field k] [Field X] [Algebra k X] {C : IntermediateField k X}
    [IsAlgClosed C] {z : Set C}

/-- An embedding carrying a transcendence basis into an algebraically
closed subfield carries the entire field into the same subfield. -/
theorem mapsTo_of_basis (hz : IsTranscendenceBasis k (Subtype.val : z → C))
    (g : X →ₐ[k] X) (hg : ∀ a ∈ z, g (a : X) ∈ C) (x : X) (hx : x ∈ C) : g x ∈ C := by
  let E := adjoin k z
  let j := g.comp C.val
  have h : E ≤ C.comap j := adjoin_le_iff.mpr hg
  let f : E →+* C := (j.toRingHom.comp (algebraMap E C)).codRestrict C.toSubring
    (fun a ↦ h a.property)
  have ha : Algebra.IsAlgebraic E C := by
    have ht := hz.isAlgebraic_field
    rwa [Subtype.range_val] at ht
  have ht : IsAlgebraic C (g x) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := E) (⟨x, hx⟩ : C)).ringHom_of_comp_eq
      f j.toRingHom f.injective (RingHom.ext fun _ ↦ rfl)
  have hm := mem_algebraicClosure_iff.mpr ht
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure C X)] at hm
  obtain ⟨a, he⟩ := mem_bot.mp hm
  rw [← he]
  exact a.property

/-- For a change of coordinates by additive constants, the
algebraically closed coefficient field stays invariant in both
directions. The constants may depend on the coordinate. -/
theorem stable_of_basis_shift (hz : IsTranscendenceBasis k (Subtype.val : z → C))
    (g : X ≃ₐ[k] X) (hg : ∀ a ∈ z, ∃ c : k, g (a : X) = a + algebraMap k X c) (x : X) :
    g x ∈ C ↔ x ∈ C := by
  have h₁ (a : C) (ha : a ∈ z) : g (a : X) ∈ C := by
    obtain ⟨c, hc⟩ := hg a ha
    rw [hc]
    exact C.add_mem a.property (C.algebraMap_mem c)
  have h₂ (a : C) (ha : a ∈ z) : g.symm (a : X) ∈ C := by
    obtain ⟨c, hc⟩ := hg a ha
    have he : g.symm (a : X) = a - algebraMap k X c := by
      apply g.injective
      rw [g.apply_symm_apply, map_sub, hc, g.commutes, add_sub_cancel_right]
    rw [he]
    exact C.sub_mem a.property (C.algebraMap_mem c)
  refine ⟨fun h ↦ ?_, mapsTo_of_basis hz g.toAlgHom h₁ x⟩
  have hs : g.symm (g x) ∈ C := mapsTo_of_basis hz g.symm.toAlgHom h₂ _ h
  rwa [g.symm_apply_apply] at hs

end GaloisCohomology
