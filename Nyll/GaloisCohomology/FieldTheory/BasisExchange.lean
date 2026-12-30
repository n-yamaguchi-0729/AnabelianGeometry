/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Exchanging one coordinate in a transcendence basis -/

public section

namespace GaloisCohomology

open AlgebraicIndependent IntermediateField

variable {F X : Type*} [Field F] [Field X] [Algebra F X] {s : Set X} {x : X}

private theorem algebraic_iff_mem (u : Set X) (y : X) :
    IsAlgebraic (adjoin F u) y ↔ y ∈ (matroid F X).closure u := by
  rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    isAlgebraic_adjoin_iff]

/-- For any transcendental element one can omit a single
coordinate of a prescribed basis. Over the field of the remaining
coordinates, that coordinate is transcendental, generates up to
algebraic extension, and is algebraic over the given element. -/
theorem exists_exchange_coordinate (hs : IsTranscendenceBasis F (Subtype.val : s → X))
    (hx : Transcendental F x) :
    ∃ t ∈ s, let E := adjoin F (s \ {t})
      Transcendental E t ∧ Algebra.IsAlgebraic E⟮t⟯ X ∧ IsAlgebraic E⟮x⟯ t := by
  let M := matroid F X
  have hb : M.IsBase s := matroid_isBase_iff.mpr hs
  have he : x ∈ M.closure s := by rw [hb.closure_eq]; exact Set.mem_univ _
  have hn : x ∉ M.closure ∅ := by
    intro h
    have ha := (algebraic_iff_mem (F := F) ∅ x).mpr h
    rw [isAlgebraic_adjoin_iff, Algebra.adjoin_empty] at ha
    exact hx (Subalgebra.isAlgebraic_of_isAlgebraic_bot ha)
  have hs' : s.Nonempty := Set.ne_empty_iff_nonempty.mp fun h ↦ hn (h ▸ he)
  have hsome : ∃ t ∈ s, x ∉ M.closure (s \ {t}) := by
    have := hs'.coe_sort
    by_contra! h
    let B (a : s) := s \ {a.val}
    have hi : (⋂ a, B a) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨a, ha⟩ := hs'
      have hy' : y ∈ s := (Set.mem_iInter.mp hy ⟨a, ha⟩).1
      exact (Set.mem_iInter.mp hy ⟨y, hy'⟩).2 rfl
    apply hn
    rw [← hi, hb.indep.closure_iInter_eq_biInter_closure_of_forall_subset
      (Js := B) (fun _ ↦ Set.sdiff_subset)]
    exact Set.mem_iInter.mpr fun a ↦ h a.val a.property
  obtain ⟨t, ht, ht'⟩ := hsome
  have hst : insert t (s \ {t}) = s := Set.insert_sdiff_self_of_mem ht
  let E := adjoin F (s \ {t})
  refine ⟨t, ht, fun h ↦ hb.indep.notMem_closure_sdiff_of_mem ht
      ((algebraic_iff_mem (F := F) _ t).mp h), ?_, ?_⟩
  · change Algebra.IsAlgebraic ((E⟮t⟯).restrictScalars F) X
    have ha := hs.isAlgebraic_field
    rw [Subtype.range_val] at ha
    unfold E
    rwa [adjoin_adjoin_left, Set.union_singleton, hst]
  change IsAlgebraic ((E⟮x⟯).restrictScalars F) t
  unfold E
  rw [adjoin_adjoin_left, Set.union_singleton, algebraic_iff_mem]
  exact Matroid.mem_closure_insert ht' (by rw [hst]; exact he)

end GaloisCohomology
