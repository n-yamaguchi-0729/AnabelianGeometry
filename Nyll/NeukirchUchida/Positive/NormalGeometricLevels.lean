/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.GeometricRadicals
public import Nyll.NeukirchUchida.Positive.ConstantExtension
public import Mathlib.FieldTheory.KrullTopology

/-! # Simultaneous geometric levels and arithmetic restriction -/

public section

universe u

open IntermediateField

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {A : Type*} [Field K] [Field A] [Algebra K A]
    (k : Type*) [Field k] [Algebra k K] [Algebra k A] [IsScalarTower k K A]
    (D : IntermediateField K A)

local notation "E" => constantExtension k D A

omit [Algebra k K] [IsScalarTower k K A] in
/-- The geometric extension at an intermediate level is a tower over the base. -/
theorem constantExtension_tower : IsScalarTower K E A :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := E) (A := A) (fun _ ↦ rfl)

attribute [local instance] constantExtension_tower

/-- At a normal finite level every arithmetic automorphism acts on the
corresponding extension of constants, including the arithmetic
automorphisms which act nontrivially on that finite level. -/
theorem restrict_normal_geometric [Normal K D] (g : Gal(A/K)) :
    ∃ σ : Gal(E/K), ∀ x : E, algebraMap E A (σ x) = g (algebraMap E A x) := by
  have hs (t : Gal(A/K)) : ∀ x ∈ E, t x ∈ E := by
    intro x hx
    change x ∈ adjoin D (algebraicClosure k A : Set A) at hx
    induction hx using adjoin_induction with
    | mem x hx =>
      exact subset_adjoin D _
        ((map_mem_algebraicClosure_iff (t.restrictScalars k).toAlgHom).2 hx)
    | algebraMap a =>
      rw [← t.restrictNormal_commutes D]
      exact IntermediateField.algebraMap_mem E _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  obtain ⟨σ, hσ⟩ := exists_restriction E g.toRingEquiv (hs g) (hs g.symm)
  have hc (x : K) : σ (algebraMap K E x) = algebraMap K E x := by
    apply (algebraMap E A).injective
    rw [← hσ, ← IsScalarTower.algebraMap_apply]
    exact g.commutes x
  exact ⟨AlgEquiv.ofCommutes σ hc, fun x ↦ (hσ x).symm⟩

variable {L B : Type*} [Field L] [Field B] [Algebra L B] [Algebra.IsAlgebraic L B]
    [IsAlgClosure K A] [Finite k] (φ : Gal(A/K) ≃ₜ* Gal(B/L))

omit [Algebra k K] [IsScalarTower k K A] in
/-- Any finite set on the opposite side is fixed at a single normal
geometric level. Every automorphism at that level is geometric. -/
theorem exists_normal_geometric_level (s : Finset B) :
    ∃ D : IntermediateField K A, FiniteDimensional K D ∧ Normal K D ∧
      ∀ t : Gal(A/constantExtension k D A),
        t.restrictScalars K ∈ (constantExtension k K A).fixingSubgroup ∧
        ∀ b ∈ s, φ (t.restrictScalars K) b = b := by
  let C := adjoin L (s : Set B)
  have : FiniteDimensional L C := finiteDimensional_adjoin
    (fun b _ ↦ Algebra.IsIntegral.isIntegral b)
  have ho := IsOpen.preimage φ.continuous C.fixingSubgroup_isOpen
  obtain ⟨F, hf, hn, hs⟩ := (krullTopology_mem_nhds_one_iff_of_normal K A _).mp
    (ho.mem_nhds (show (1 : Gal(A/K)) ∈ φ ⁻¹' (C.fixingSubgroup : Set Gal(B/L)) by
      rw [Set.mem_preimage, map_one]; exact C.fixingSubgroup.one_mem))
  let H := constantExtension k F A
  refine ⟨F, hf, hn, fun t ↦ ⟨?_, ?_⟩⟩
  · apply (geometric_iff_fixes_torsion k _).mpr
    intro n hn z hz
    exact t.commutes (⟨z, root_mem_constantExtension hn hz⟩ : H)
  have ht : t.restrictScalars K ∈ F.fixingSubgroup :=
    (mem_fixingSubgroup_iff _ _).mpr fun a ha ↦
      t.commutes (⟨a, H.algebraMap_mem (⟨a, ha⟩ : F)⟩ : H)
  exact fun b hb ↦ (mem_fixingSubgroup_iff C _).mp (hs ht) b (subset_adjoin L _ hb)

end Nyll.NeukirchUchida.Positive
