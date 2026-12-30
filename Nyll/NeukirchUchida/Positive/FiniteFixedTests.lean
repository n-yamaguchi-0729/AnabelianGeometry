/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Perfection
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # Finite point tests for corresponding finite Galois groups -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {K L D E : Type*} [Field K] [Field L] [Field D] [Field E]
    [Algebra K E] [Algebra L D] [FiniteDimensional K E] [FiniteDimensional L D]
    (l : Type*) [Field l] [Finite l] [Algebra l L] [Algebra.EssFiniteType l L]

include l in
omit [FiniteDimensional K E] in
private theorem finite_fixed_tests (τ : Gal(D/L)) :
    ∃ s : Set D, s.Finite ∧ (∀ x ∈ s, τ x = x) ∧
      ∀ (j : D →+* E) (σ : Gal(E/K)), (∀ x ∈ s, σ (j x) = j x) →
        ∀ x : D, τ x = x → σ (j x) = j x := by
  let F := fixedField (Subgroup.zpowers τ)
  let _ : Algebra l F := ((algebraMap L F).comp (algebraMap l L)).toAlgebra
  have : IsScalarTower l L F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType l F := Algebra.EssFiniteType.comp l L F
  obtain ⟨s, hs, he⟩ := fg_def.mp (fg_top l F)
  let t := s ∪ Set.range (algebraMap l F)
  have ht : t.Finite := hs.union (Set.finite_range _)
  refine ⟨_, ht.image (algebraMap F D), ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact (mem_fixedField_iff _ _).mp x.property τ (Subgroup.mem_zpowers τ)
  intro j σ h x hx
  have hτ : Subgroup.zpowers τ ≤ MulAction.stabilizer Gal(D/L) x := Subgroup.zpowers_le.mpr hx
  have hxF : x ∈ F := (mem_fixedField_iff _ _).mpr fun _ hg ↦ hτ hg
  let i := j.comp (algebraMap F D)
  suffices hfix : ∀ y : F, σ (i y) = i y from hfix ⟨x, hxF⟩
  intro y
  have hy : y ∈ adjoin l s := he.symm ▸ mem_top
  induction hy using adjoin_induction with
  | mem a ha => exact h _ ⟨a, Or.inl ha, rfl⟩
  | algebraMap c => exact h _ ⟨_, Or.inr ⟨c, rfl⟩, rfl⟩
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]

include l in
/-- Each finite group test can be made on a finite list of field
elements independent of the embedding. Use generators of the fixed
fields of the image elements. -/
theorem finite_stabilizer_tests (q : Gal(E/K) → Gal(D/L)) :
    ∃ t : Set D, t.Finite ∧ ∀ j : D →+* E,
      (∀ x ∈ t, ∀ σ : Gal(E/K), q σ x = x → σ (j x) = j x) ↔
        ∀ (x : D) (σ : Gal(E/K)), q σ x = x → σ (j x) = j x := by
  choose s hs ht hc using fun σ : Gal(E/K) ↦
    finite_fixed_tests (K := K) (E := E) l (q σ)
  refine ⟨_, Set.finite_iUnion hs, fun j ↦ ⟨?_, fun h x _ ↦ h x⟩⟩
  intro h x σ hx
  exact hc σ j σ (fun y hy ↦ h y (Set.mem_iUnion.mpr ⟨σ, hy⟩) σ (ht σ y hy)) x hx

end Nyll.NeukirchUchida.Positive
