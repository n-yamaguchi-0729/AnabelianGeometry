/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.RationalCoordinates
public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.IndependentLifts
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Embedding the residue into an algebraically closed ambient field -/

public section

namespace ValuationSubring

open IsLocalRing IntermediateField

variable {k A : Type*} [Field k] [Field A] [Algebra k A] [IsAlgClosed A]

/-- A place trivial on the coefficient field admits an embedding
of its residue field back into the ambient algebraically closed
field, compatible with the given inclusion of coefficients.
Only the coefficients are required to lift to their prescribed values. -/
theorem exists_residue_embedding (V : ValuationSubring A) (h : ∀ a : k, algebraMap k A a ∈ V) :
    ∃ e : ResidueField V →+* A, e.comp (V.coefficientReduction h) = algebraMap k A := by
  let _ : Algebra k V := ((algebraMap k A).codRestrict V h).toAlgebra
  let _ : Algebra k (ResidueField V) := (V.coefficientReduction h).toAlgebra
  let i : V →ₐ[k] A := { toRingHom := V.subtype, commutes' := fun _ ↦ rfl }
  let r : V →ₐ[k] ResidueField V := { toRingHom := residue V, commutes' := fun _ ↦ rfl }
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (ResidueField V)
  choose u hu using fun a : s ↦ residue_surjective a.val
  have hr : AlgebraicIndependent k (r ∘ u) := by
    change AlgebraicIndependent k (fun a ↦ residue V (u a))
    simp_rw [hu]
    exact hs.1
  have hi := (independent_residue_lifts k i (fun _ ↦ rfl) r (fun _ ↦ rfl) hr).1
  let E := adjoin k (Set.range (Subtype.val : s → ResidueField V))
  let f : E →ₐ[k] A := (adjoin k (Set.range (i ∘ u))).val.comp
    (hs.1.aevalEquivField.symm.trans hi.aevalEquivField).toAlgHom
  let _ : Algebra E A := f.toRingHom.toAlgebra
  have tower : IsScalarTower k E A := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have : Algebra.IsAlgebraic E (ResidueField V) := hs.isAlgebraic_field
  let g : ResidueField V →ₐ[E] A := IsAlgClosed.lift
  exact ⟨g.toRingHom, RingHom.ext fun c ↦ (g.restrictScalars k).commutes c⟩

end ValuationSubring
