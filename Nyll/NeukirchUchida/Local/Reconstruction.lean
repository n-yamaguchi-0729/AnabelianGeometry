/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Additive
public import Nyll.NeukirchUchida.Local.Multiplicativity
public import Nyll.NeukirchUchida.Local.Criterion

/-! # The filtered local Neukirch–Uchida theorem -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

variable {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra L B]
    [IsSepClosure K A] [IsSepClosure L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- Pointed realization in arbitrary separable closures. The finite upper
tests are the only compatibility required of the group isomorphism. -/
theorem FiniteUpper.realization (h : FiniteUpper φ) :
    ∃! e : B ≃+* A, (∃ τ : L ≃+* K, ∀ x : L,
        e (algebraMap L B x) = algebraMap K A (τ x)) ∧
      ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)) := by
  obtain ⟨a, ha, he, hn⟩ := h.additive
  obtain ⟨e, hf⟩ := realization_of_additive a ha he hn
  exact ⟨e, ⟨(existsUnique_baseEquiv φ e hf).exists, hf⟩,
    fun _ h' ↦ realization_unique φ h'.2 hf⟩

/-- Preserving upper numbering on the finite quotients is necessary and
sufficient for a pointed realization. -/
theorem finiteUpper_iff_realization :
    FiniteUpper φ ↔ ∃ e : B ≃+* A,
      ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)) := by
  constructor
  · intro h
    obtain ⟨e, ⟨-, he⟩, -⟩ := h.realization
    exact ⟨e, he⟩
  exact fun ⟨e, he⟩ ↦ finiteUpper_of_realization e he

/-- Every continuous isomorphism preserving the entire upper ramification
filtration of two nonarchimedean local fields comes from a unique isomorphism
of the separable closures over an isomorphism of the base fields. This
includes mixed characteristic, equal characteristic and residue prime two. -/
theorem filteredPointed (K L : Type*) [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] :
    FilteredPointed K L :=
  fun φ h ↦ FiniteUpper.realization (φ := φ) (finiteUpper_iff.mpr h)

variable {ψ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}

/-- In the standard models the condition can be stated directly on the
absolute groups, or by realizability on cofinal finite levels. -/
theorem preservesUpper_iff_cofinal :
    PreservesUpper ψ ↔ GaloisLevel.CofinalRealization ψ :=
  ⟨fun h ↦ realization_iff_finite.mp (filteredPointed K L ψ h), preservesUpper_of_cofinal⟩

/-- The filtered outer isomorphisms are exactly the isomorphisms of the
two underlying fields. -/
theorem outerMap_bijective :
    Function.Bijective (outerMap (K := K) (L := L)) :=
  ⟨outerMap_injective, filteredPointed_iff_surjective.mp (filteredPointed K L)⟩

end Nyll.NeukirchUchida.Local
