/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Simultaneous norm embeddings

Represent a finite norm by a product in one finite subfield of the
ambient algebraic closure. Each factor comes from an automorphism of
the whole closure. The given embedding uses the identity automorphism.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField Module

variable (R F A : Type*) [Field R] [Field F] [Field A] [CharZero R] [CharZero A]
    [Algebra R F] [Algebra R A] [Algebra F A] [IsScalarTower R F A]
    [FiniteDimensional R F] [IsAlgClosure R A]

/-- A simultaneous realization of the norm product formula by changes of
coordinates on the ambient closure, keeping the original embedding fixed. -/
theorem exists_norm_embeddings :
    ∃ (E : IntermediateField R A) (_ : FiniteDimensional R E)
      (σ : (F →ₐ[R] A) → F →+* E) (g : (F →ₐ[R] A) → Gal(A/ℚ)),
      (∀ x : F, algebraMap R E (Algebra.norm R x) = ∏ i, σ i x) ∧
      (∀ i x, (σ i x : A) = g i (algebraMap F A x)) ∧
      g (IsScalarTower.toAlgHom R F A) = 1 := by
  classical
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed R
  let E := normalClosure R F A
  let σ (i : F →ₐ[R] A) : F →+* E :=
    i.toRingHom.codRestrict E fun x ↦ i.fieldRange_le_normalClosure ⟨x, rfl⟩
  have ext (i : F →ₐ[R] A) : ∃ g : Gal(A/ℚ), (∀ x, i x = g (algebraMap F A x)) ∧
      (i = IsScalarTower.toAlgHom R F A → g = 1) := by
    by_cases hi : i = IsScalarTower.toAlgHom R F A
    · subst i
      exact ⟨1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let a := AlgEquiv.ofBijective (i.liftNormal A) (AlgHom.normal_bijective R A A _)
    refine ⟨a.restrictScalars ℚ, fun x ↦ ?_, fun h ↦ (hi h).elim⟩
    exact (i.liftNormal_commutes A x).symm
  choose g hg h₁ using ext
  refine ⟨E, inferInstance, σ, g, fun x ↦ ?_, fun i x ↦ hg i x, h₁ _ rfl⟩
  apply (algebraMap E A).injective
  rw [← IsScalarTower.algebraMap_apply R E A, map_prod,
    Algebra.norm_eq_prod_embeddings R A]
  rfl

omit [CharZero R] [CharZero A] [Algebra F A] [IsScalarTower R F A]
    [IsAlgClosure R A] in
/-- The number of factors in the simultaneous norm test never exceeds the field degree. -/
theorem norm_embedding_count :
    Fintype.card (F →ₐ[R] A) ≤ finrank R F := by
  rw [← Nat.card_eq_fintype_card]
  exact card_algHom_le_finrank R F A

end Nyll.NeukirchUchida.Horizontal
