/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.GroupTheory.CosetCover

/-!
# One transcendental element generating a composite extension

A finitely generated subfield of positive transcendence degree in an
algebraic extension is contained in a finite intermediate field. One
element of that subfield generates its compositum with the base, and may
be chosen transcendental over the rationals.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField

variable {F A : Type*} [Field F] [Field A] [CharZero F] (R : Type*)
    [Field R] [CharZero R] [Algebra R A]

private theorem primitive_image_finite [CharZero A] [FiniteDimensional R A]
    (i : F →+* A) {x : F} (hx : Transcendental ℚ x) :
    ∃ t : F, Transcendental ℚ t ∧ ∀ a, i a ∈ R⟮i t⟯ := by
  classical
  have : Finite (IntermediateField R A) :=
    Field.finite_intermediateField_of_exists_primitive_element R A
      (Field.exists_primitive_element R A)
  let S := {E : IntermediateField R A // ∃ a, i a ∉ E}
  let U : Option S → Subspace ℚ F
    | none => (algebraicClosure ℚ F).toSubalgebra.toSubmodule
    | some E => ((E.val.restrictScalars ℚ).comap i.toRatAlgHom).toSubalgebra.toSubmodule
  by_contra! h
  have hcover : ⋃ s, (U s : Set F) = Set.univ := by
    refine Set.eq_univ_of_forall fun t ↦ Set.mem_iUnion.mpr ?_
    by_cases ht : IsAlgebraic ℚ t
    · exact ⟨none, mem_algebraicClosure_iff.mpr ht⟩
    exact ⟨some ⟨R⟮i t⟯, h t ht⟩, mem_adjoin_simple_self R (i t)⟩
  obtain ⟨s, hs⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcover
  have hall (a : F) : a ∈ U s := by rw [hs]; trivial
  cases s with
  | none => exact hx (mem_algebraicClosure_iff.mp (hall x))
  | some E =>
    obtain ⟨a, ha⟩ := E.property
    exact ha (hall a)

/-- A primitive generator for the compositum can be chosen in the given
subfield itself, avoiding all elements algebraic over the rationals. -/
theorem primitive_image [Algebra.EssFiniteType ℚ F] [Algebra.IsAlgebraic R A]
    (i : F →+* A) {x : F} (hx : Transcendental ℚ x) :
    ∃ t : F, Transcendental ℚ t ∧ ∀ a, i a ∈ R⟮i t⟯ := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap R A).injective
  obtain ⟨s, hs, he⟩ := fg_def.mp (fg_top_iff.mpr (show Algebra.EssFiniteType ℚ F by
    infer_instance))
  let M := adjoin R (i '' s)
  have : Finite (i '' s) := (hs.image i).to_subtype
  have : FiniteDimensional R M := finiteDimensional_adjoin fun _ _ ↦
    Algebra.IsIntegral.isIntegral _
  have hi : (⊤ : IntermediateField ℚ F) ≤ (M.restrictScalars ℚ).comap i.toRatAlgHom := by
    rw [← he]
    exact adjoin_le_iff.mpr fun a ha ↦ subset_adjoin R _ ⟨a, ha, rfl⟩
  let f : F →+* M := i.codRestrict M (fun a ↦ hi (show a ∈ (⊤ : IntermediateField ℚ F) from
    trivial))
  obtain ⟨t, ht, h⟩ := primitive_image_finite R f hx
  have hle : R⟮f t⟯ ≤ R⟮i t⟯.comap M.val :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self R (i t))
  exact ⟨t, ht, fun a ↦ hle (h a)⟩

end Nyll.NeukirchUchida.Horizontal
