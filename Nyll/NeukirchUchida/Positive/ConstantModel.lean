/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ConstantDegree

/-! # A finite model after adjoining prescribed constants -/

@[expose] public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField Module

variable (M : Type*) {A l : Type*} [Field M] [Field A] [Field l]
    [Algebra M A] (i : l →+* A)

local notation "E" => adjoin M (Set.range i)

/-- The prescribed embedding of the constant field into the compositum. -/
noncomputable def adjoinedConstantsMap : l →+* E :=
  i.codRestrict E fun x ↦ subset_adjoin _ _ (Set.mem_range_self x)

/-- The finite model and the chosen constants generate their compositum. -/
theorem adjoinedConstants_generated (S : Subfield E) (hm : ∀ x, algebraMap M E x ∈ S)
    (hi : ∀ y, adjoinedConstantsMap M i y ∈ S) : S = ⊤ := by
  let T := (S.map (algebraMap E A)).toIntermediateField (K := M)
    (fun x ↦ ⟨_, hm x, rfl⟩)
  have ht : E ≤ T := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hi x, rfl⟩
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨y, hy, he⟩ := ht x.property
  exact (show y = x from Subtype.ext he) ▸ hy

variable [Finite l] [Algebra.IsAlgebraic M A]

/-- Finite constants give a finite compositum. -/
theorem finite_adjoined_constants : FiniteDimensional M E := by
  have : Finite (Set.range i) := Set.finite_range _
  exact finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x

variable {k : Type*} [Field k] [Finite k] [Algebra k M] [Algebra.EssFiniteType k M]

/-- Scalar extension by finite constants keeps the same transcendence
basis and does not increase the degree of the corresponding norm. -/
theorem adjoinedConstants_degree (p : ℕ) [Fact p.Prime] [CharP M p]
    (hc : ∀ x : k, ∃ y, i y = algebraMap M A (algebraMap k M x))
    {s : Set M} (hs : IsTranscendenceBasis k (Subtype.val : s → M)) :
    let _ : Algebra l E := (adjoinedConstantsMap M i).toAlgebra
    IsTranscendenceBasis l (Subtype.val : (algebraMap M E '' s) → E) ∧
    finrank (adjoin l (algebraMap M E '' s)) E ≤ finrank (adjoin k s) M := by
  intro algE
  have := finite_adjoined_constants M i
  have := finite_over_basis hs
  refine ⟨basis_after_constants p hs, degree_after_constants ?_ (adjoinedConstants_generated M i)⟩
  intro x
  obtain ⟨y, hy⟩ := hc x
  exact ⟨y, Subtype.ext hy⟩

end Nyll.NeukirchUchida.Positive
