/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ArithmeticProjection
public import Nyll.NeukirchUchida.Positive.Curve.SeparableLevels

/-! # Restriction to geometric and finite constant extensions -/

public section

universe u

open IntermediateField

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]

section

variable (φ : Gal(A/K) ≃ₜ* Gal(B/L))

private theorem restrict_unique (D : IntermediateField K A) (C : IntermediateField L B)
    (h : ∀ g : Gal(A/K), g ∈ D.fixingSubgroup ↔ φ g ∈ C.fixingSubgroup) :
    ∃! ψ : Gal(A/D) ≃ₜ* Gal(B/C),
      ∀ g, (ψ g).restrictScalars L = φ (g.restrictScalars K) := by
  have : IsAlgClosure D A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) D⟩
  have : IsAlgClosure C B :=
    ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.tower_top (K := L) C⟩
  obtain ⟨ψ, hψ⟩ := restrict_absolute (D := D) (C := C) φ fun g ↦ by
    have hi := h g
    rw [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff] at hi
    exact ⟨fun hs y ↦ (hi.mp fun x hx ↦ hs ⟨x, hx⟩) y y.property,
      fun hs x ↦ (hi.mpr fun y hy ↦ hs ⟨y, hy⟩) x x.property⟩
  refine ⟨ψ, hψ, fun τ hτ ↦ ?_⟩
  apply ContinuousMulEquiv.ext
  intro g
  exact AlgEquiv.restrictScalars_injective L ((hτ g).trans (hψ g).symm)

omit [IsAlgClosure K A] in
private theorem fixes_range {Ω : Type*} [Field Ω] (i : Ω →+* A) (g : Gal(A/K)) :
    g ∈ (adjoin K (Set.range i)).fixingSubgroup ↔ ∀ x, g (i x) = i x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x ↦ h _ (subset_adjoin K _ (Set.mem_range_self x)), fun h x hx ↦ ?_⟩
  let D := adjoin K (Set.range i)
  have he : g.toAlgHom.comp D.val = D.val := by
    apply adjoin_algHom_ext K
    rintro _ ⟨a, rfl⟩
    exact h a
  exact DFunLike.congr_fun he ⟨x, hx⟩

end

variable [Infinite K] [Infinite L] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

include k l in
/-- A common algebraic extension of finite fields yields matching arithmetic
subgroups after adjoining its images to the two ground fields. -/
theorem restrict_adjoin_constants {Ω : Type*} [Field Ω] (c : Type*) [Field c] [Finite c]
    [Algebra c Ω] [Algebra.IsAlgebraic c Ω] (i : Ω →+* A) (j : Ω →+* B) :
    ∃! ψ : Gal(A/adjoin K (Set.range i)) ≃ₜ* Gal(B/adjoin L (Set.range j)),
      ∀ g, (ψ g).restrictScalars L = φ (g.restrictScalars K) := by
  apply restrict_unique
  intro g
  rw [fixes_range, fixes_range]
  refine forall_congr' fun x ↦ ?_
  obtain ⟨y, hy, hy'⟩ := align_constants k l c i j φ g x
  rw [hy, hy', i.injective.eq_iff, j.injective.eq_iff]

/-- The induced topological isomorphism of geometric absolute Galois groups
is uniquely specified by the original isomorphism and the two inclusions. -/
theorem restrict_geometric [Algebra k A] [Algebra l B]
    [IsScalarTower k K A] [IsScalarTower l L B] :
    ∃! ψ : Gal(A/constantExtension k K A) ≃ₜ* Gal(B/constantExtension l L B),
      ∀ g, (ψ g).restrictScalars L = φ (g.restrictScalars K) :=
  restrict_unique φ _ _ (geometric_kernel_iff k l φ)

end Nyll.NeukirchUchida.Positive
