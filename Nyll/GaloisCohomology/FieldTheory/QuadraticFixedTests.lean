/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.FiniteGeneration.Basic
public import Mathlib.FieldTheory.Galois.Profinite

/-! # Finite tests for quadratic radicals in a Galois action -/

public section

universe u

open ProCGroups.FiniteGeneration

namespace GaloisCohomology

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsGalois K A]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The action on all square roots of fixed elements of a topologically
finitely generated group can be detected on finitely many square roots.
The group action need not be faithful. -/
theorem exists_finite_quadratic_tests (ρ : G →* Gal(A/K)) (hc : Continuous ρ)
    (hfg : TopologicallyFinitelyGenerated G) :
    ∃ t : Set A, t.Finite ∧ ∀ g : G, (∀ w ∈ t, ρ g w = w) →
      ∀ z : A, (∀ τ : G, ρ τ (z ^ 2) = z ^ 2) → ρ g z = z := by
  classical
  obtain ⟨s, hs⟩ := hfg
  let D := {z : A // z ≠ 0 ∧ ∀ τ : G, ρ τ (z ^ 2) = z ^ 2}
  let f (z : D) : s → Prop := fun τ ↦ ρ τ.val z.val = z.val
  choose w hw using fun i : Set.range f ↦ i.property
  refine ⟨Set.range (fun i ↦ (w i).val), Set.finite_range _, ?_⟩
  intro g hg z hz
  by_cases he : z = 0
  · rw [he, map_zero]
  let i : Set.range f := ⟨f ⟨z, he, hz⟩, _, rfl⟩
  let y : A := (w i).val
  let S := MulAction.stabilizer Gal(A/K) (z * y)
  have hS : IsClosed (S.comap ρ : Set G) :=
    (S.isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral _)).preimage hc
  have hgen : Subgroup.closure (↑s : Set G) ≤ S.comap ρ := by
    rw [Subgroup.closure_le]
    intro τ hτ
    have ht : ρ τ y = y ↔ ρ τ z = z := Iff.of_eq (congrFun (hw i) ⟨τ, hτ⟩)
    change ρ τ (z * y) = z * y
    rw [map_mul]
    by_cases hwz : ρ τ z = z
    · rw [hwz, ht.mpr hwz]
    have h₁ := hz τ
    have h₂ : ρ τ (y ^ 2) = y ^ 2 := (w i).property.2 τ
    rw [map_pow, sq_eq_sq_iff_eq_or_eq_neg] at h₁ h₂
    rw [h₁.resolve_left hwz, h₂.resolve_left (mt ht.mp hwz), neg_mul_neg]
  have ht := Subgroup.topologicalClosure_minimal _ hgen hS
  unfold ProCGroups.Generation.TopologicallyGenerates at hs
  rw [hs] at ht
  have hh : ρ g (z * y) = z * y := ht (Subgroup.mem_top g)
  rw [map_mul, hg y ⟨i, rfl⟩] at hh
  exact mul_right_cancel₀ (w i).property.1 hh

end GaloisCohomology
