/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorPoles
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # Dependence of functions detected by their poles -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField IsLocalRing

universe u

/-- A relative divisor of a finitely generated function field
remains divisorial on restriction of the coefficient field. -/
theorem IsDivisorial.restrictScalars (k : Type*) [Field k] {F D : Type u}
    [Field F] [Field D] [Algebra k F] [Algebra F D] [Algebra k D]
    [IsScalarTower k F D] [Algebra.EssFiniteType k F] {V : ValuationSubring D}
    (h : IsDivisorial F V) : IsDivisorial k V := by
  obtain ⟨j, hj, hdim⟩ := h.2
  let R := ResidueField V
  let _ : Algebra k R := ((algebraMap F R).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨h.1, inferInstanceAs (Algebra k R), Algebra.EssFiniteType.comp k F R, ?_⟩
  rw [← trdeg_add_eq (A := R) k F, ← trdeg_add_eq (A := D) k F, add_assoc, hdim]

variable {K A : Type*} [Field K] [Field A] (k : Type*) [Field k] [Finite k]
    [Algebra k K] [Algebra.EssFiniteType k K] [Algebra K A] [Algebra.IsAlgebraic K A]
    [Algebra k A] [IsScalarTower k K A]

/-- Algebraically independent functions can be separated at one
divisor. The first function is regular and the second has a pole.
The functions may be taken anywhere in the algebraic closure. -/
theorem separates_independent {x y : A} (hy : Transcendental (adjoin k {x}) y) :
    ∃ U : ValuationSubring A, IsDivisorial k (U.comap (algebraMap K A)) ∧ x ∈ U ∧ y ∉ U := by
  let D := adjoin K ({x, y} : Set A)
  have : FiniteDimensional K D := finiteDimensional_adjoin
    (fun z _ ↦ Algebra.IsIntegral.isIntegral z)
  have : Algebra.EssFiniteType k D := Algebra.EssFiniteType.comp k K D
  have : IsScalarTower k D A := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k K D, ← IsScalarTower.algebraMap_apply K D A,
      IsScalarTower.algebraMap_apply k K A]
  let F := adjoin k ({x} : Set A)
  have hx : x ∈ D := subset_adjoin _ _ (Or.inl rfl)
  have hF : F ≤ D.restrictScalars k := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  let _ : Algebra F D := (inclusion hF).toRingHom.toAlgebra
  have : IsScalarTower k F D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F D A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType F D := Algebra.EssFiniteType.of_comp k F D
  let z : D := ⟨y, subset_adjoin _ _ (Or.inr rfl)⟩
  have hz : Transcendental F z :=
    (transcendental_algebraMap_iff (algebraMap D A).injective).mp hy
  obtain ⟨V, hv, hc, hn⟩ := exists_relative_divisorial_pole F hz
  obtain ⟨U, hU⟩ := Horizontal.prolong (A := A) V
  refine ⟨U, (divisorial_iff_level (D := D) k).mpr ?_, ?_, ?_⟩
  · rw [hU]
    exact hv.restrictScalars k
  · have h := hc ⟨x, mem_adjoin_simple_self _ _⟩
    rw [← hU] at h
    exact h
  intro h
  apply hn
  rw [← hU]
  exact h

/-- A function without poles away from those of a given function
must be algebraic over the corresponding one-variable subfield. -/
theorem isAlgebraic_of_poles {x y : A}
    (h : ∀ U : ValuationSubring A, IsDivisorial k (U.comap (algebraMap K A)) →
      x ∈ U → y ∈ U) :
    IsAlgebraic (adjoin k {x}) y := by
  by_contra hn
  obtain ⟨U, hu, hx, hy⟩ := separates_independent (K := K) k hn
  exact hy (h U hu hx)

end Nyll.NeukirchUchida.Positive
