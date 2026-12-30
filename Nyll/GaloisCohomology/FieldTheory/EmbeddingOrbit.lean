/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.DisjointOrbit

/-! # Descending finite orbits into a specified field image -/

public section

namespace GaloisCohomology

open IntermediateField

variable {k A C X J : Type*} [Field k] [Field A] [Field C] [Field X]
    [Algebra k A] [Algebra k C] [IsAlgClosed A] [IsAlgClosed C] [IsAlgClosed X] [Infinite k]

omit [Infinite k] [IsAlgClosed X] in
/-- The image of an algebraically closed field is algebraically
closed, without restrictions on the universes of the fields. -/
theorem closed_fieldRange [Algebra k X] (i : A →ₐ[k] X) : IsAlgClosed i.fieldRange := by
  let f := (AlgEquiv.ofInjectiveField i).toRingEquiv
  constructor
  intro p
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective f.toRingHom f.surjective p
  exact IsAlgClosed.splits_domain q

/-- A criterion using only ring embeddings and independence of one
basis. The two fields need not be presented as subfields, nor carry
a specified algebra structure on the common ambient field. -/
theorem range_of_finite_orbit (i : A →+* X) (j : C →+* X)
    (he : ∀ a : k, i (algebraMap k A a) = j (algebraMap k C a)) (b : Module.Basis J k A)
    (hi : let _ := j.toAlgebra
          LinearIndependent C (i ∘ b)) {x : X}
    (hx : {y | ∃ g : RingAut X, (∀ a, g (i a) = i a) ∧
      (∀ z, g z ∈ Set.range j ↔ z ∈ Set.range j) ∧ g x = y}.Finite) : x ∈ Set.range i := by
  let _ : Algebra k X := (i.comp (algebraMap k A)).toAlgebra
  let _ : Algebra C X := j.toAlgebra
  have tower := IsScalarTower.of_algebraMap_eq (R := k) (S := C) (A := X) he
  let f : A →ₐ[k] X := { toRingHom := i, commutes' := fun _ ↦ rfl }
  let u := IsScalarTower.toAlgHom k C X
  have hf : IsAlgClosed f.fieldRange := closed_fieldRange f
  have hu : IsAlgClosed u.fieldRange := closed_fieldRange u
  have hd : f.fieldRange.LinearDisjoint C := by
    apply LinearDisjoint.of_basis_left (b.map (AlgEquiv.ofInjectiveField f).toLinearEquiv)
    exact hi
  apply mem_of_finite_orbit f.fieldRange u.fieldRange (linearDisjoint_iff'.mpr hd)
  apply hx.subset
  rintro _ ⟨g, hg, h, rfl⟩
  exact ⟨g, fun a ↦ hg (i a) ⟨a, rfl⟩, h, rfl⟩

end GaloisCohomology
