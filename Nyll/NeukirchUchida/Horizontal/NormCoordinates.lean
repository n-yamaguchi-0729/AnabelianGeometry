/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.NormConjugates
public import Nyll.NeukirchUchida.Horizontal.FieldRestriction

/-! # A common field for the conjugates in the norm formula -/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing Module

universe u v w

/-- Ambient fields, embeddings, and changes of coordinates for one norm.
The index for the original embedding uses the identity on the closure. -/
structure NormCoordinates (R : Type u) (F : Type v) (A : Type w)
    [Field R] [Field F] [Field A] [CharZero A] [Algebra R F] [Algebra F A] where
  /-- The common finite extension. -/
  E : Type w
  /-- The field structure on the common extension. -/
  [field : Field E]
  /-- The inclusion of the rational subfield. -/
  [base : Algebra R E]
  /-- The embedding of the common extension into the closure. -/
  [ambient : Algebra E A]
  /-- Finiteness over the rational subfield. -/
  [finite : FiniteDimensional R E]
  /-- The finite indexing set. -/
  I : Type (max v w)
  /-- The finite enumeration used to form the product. -/
  [index : Fintype I]
  /-- A bound on the number of factors. -/
  count : Fintype.card I ≤ finrank R F
  /-- All the embeddings contributing to the norm. -/
  σ : I → F →+* E
  /-- Extensions of these embeddings to the absolute closure. -/
  g : I → Gal(A/ℚ)
  /-- Both maps from the rational field into the closure agree. -/
  commutes : ∀ r, algebraMap E A (algebraMap R E r) = algebraMap F A (algebraMap R F r)
  /-- The norm formula. -/
  product : ∀ x : F, algebraMap R E (Algebra.norm R x) = ∏ a, σ a x
  /-- Each change of coordinates restricts to its specified embedding. -/
  lift : ∀ a x, algebraMap E A (σ a x) = g a (algebraMap F A x)
  /-- The original coordinate. -/
  original : I
  /-- The chosen extension at the original coordinate is the identity. -/
  identity : g original = 1

attribute [instance] NormCoordinates.field NormCoordinates.base NormCoordinates.ambient
  NormCoordinates.finite NormCoordinates.index

variable {R : Type u} {F : Type v} {A : Type w} [Field R] [Field F] [Field A] [CharZero A]
    [Algebra R F] [Algebra F A]

theorem exists_norm_coordinates (R F A : Type*) [Field R] [Field F] [Field A]
    [CharZero R] [CharZero A] [Algebra R F] [Algebra F A] [FiniteDimensional R F]
    [IsAlgClosure F A] : Nonempty (NormCoordinates R F A) := by
  let alg : Algebra R A := Algebra.compHom A (algebraMap R F)
  have : IsScalarTower R F A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsAlgClosure R A := ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.trans R F A⟩
  obtain ⟨E, hE, σ, g, h, he, hi⟩ := exists_norm_embeddings R F A
  exact ⟨⟨E, F →ₐ[R] A, norm_embedding_count R F A, σ, g, fun _ ↦ rfl,
    h, he, IsScalarTower.toAlgHom R F A, hi⟩⟩

/-- The common finite extension still has number field residue whenever
the original field does. -/
theorem NormCoordinates.numberField (C : NormCoordinates R F A) (U : ValuationSubring A)
    [NumberField (ResidueField (U.comap (algebraMap F A)))] :
    NumberField (ResidueField (U.comap (algebraMap C.E A))) := by
  let V := U.comap (algebraMap C.E A)
  let T := V.comap (algebraMap R C.E)
  let S := U.comap (algebraMap F A)
  have h : T = S.comap (algebraMap R F) := by
    unfold T V S
    rw [ValuationSubring.comap_comap, ValuationSubring.comap_comap]
    exact congrArg U.comap (RingHom.ext C.commutes)
  have : NumberField (ResidueField T) := by
    have h' := numberField_of_map (ResidueField.map (S.comapHom (algebraMap R F)))
    rwa [← h] at h'
  have := (Rigid.residue_finrank V R).1
  have : CharZero (ResidueField V) := charZero_of_injective_algebraMap
    (algebraMap (ResidueField T) (ResidueField V)).injective
  exact { to_finiteDimensional := Module.Finite.trans (ResidueField T) _ }

end Nyll.NeukirchUchida.Horizontal
