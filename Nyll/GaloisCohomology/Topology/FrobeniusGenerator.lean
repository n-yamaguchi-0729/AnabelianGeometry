/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.FieldExtensions.FiniteFrobeniusFixed
public import Mathlib.FieldTheory.Galois.Infinite

/-! # Frobenius generates the Galois group over a finite field -/

public section

universe u v

namespace GaloisCohomology

/-- Integer powers of the arithmetic Frobenius are dense for every
Galois extension of a finite field. -/
theorem dense_frobenius_zpowers (k : Type u) [Field k] [Fintype k]
    (L : Type v) [Field L] [Algebra k L] [IsGalois k L] :
    Dense (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic k L) : Set Gal(L/k)) := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  let H : ClosedSubgroup Gal(L/k) :=
    ⟨(Subgroup.zpowers σ).topologicalClosure, isClosed_closure⟩
  have hs : σ ∈ H.toSubgroup :=
    Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers σ)
  have hf : IntermediateField.fixedField H.toSubgroup = ⊥ := by
    refine le_bot_iff.mp fun x hx ↦ ?_
    rw [IntermediateField.mem_fixedField_iff] at hx
    rw [IntermediateField.mem_bot]
    exact (LocalClassFieldTheory.mem_range_algebraMap_iff_frobenius_fixed_in k L x).mpr
      (hx σ hs)
  have he := InfiniteGalois.fixingSubgroup_fixedField H
  rw [hf, IntermediateField.fixingSubgroup_bot] at he
  intro g
  change g ∈ H.toSubgroup
  rw [← he]
  trivial

end GaloisCohomology
