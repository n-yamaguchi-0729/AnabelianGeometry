/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import StacksFrontier.AlgebraicGeometry.GradedSections.Avoidance
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.FiniteSetAffineOpen

/-! # A projective basic open containing finitely many points -/

@[expose] public section

namespace AlgebraicGeometry.Proj

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- A finite set of points in an open of `Proj` lies in a positive-degree basic open inside it. -/
theorem exists_basicOpen_le_forall_mem_of_finset (U : (Proj 𝒜).Opens) (S : Finset (Proj 𝒜))
    (hS : ∀ x ∈ S, x ∈ U) :
    ∃ (n : ℕ) (f : A), 0 < n ∧ f ∈ 𝒜 n ∧ basicOpen 𝒜 f ≤ U ∧
      ∀ x ∈ S, x ∈ basicOpen 𝒜 f := by
  obtain ⟨f, n, hn, hf, hU, hmem⟩ :=
    exists_basicOpen_le_and_subset 𝒜 U (S : Set (Proj 𝒜)) S.finite_toSet hS
  exact ⟨n, f, hn, hf, hU, hmem⟩

end AlgebraicGeometry.Proj

namespace AlgebraicGeometry

open CategoryTheory

universe u v

/-- A finite set on a scheme affine over a projective spectrum lies in a common affine open. -/
theorem exists_isAffineOpen_forall_mem_of_isAffineHom_proj
    {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{u}} (ι : X ⟶ Proj 𝒜) [IsAffineHom ι]
    (S : Finset X) :
    ∃ W : X.Opens, IsAffineOpen W ∧ ∀ x ∈ S, x ∈ W := by
  let T := ι.base '' (S : Set X)
  have hT : T.Finite := S.finite_toSet.image ι.base
  obtain ⟨f, n, hn, hf, -, hcover⟩ :=
    Proj.exists_basicOpen_le_and_subset 𝒜 ⊤ T hT (fun _ _ => trivial)
  refine ⟨ι ⁻¹ᵁ Proj.basicOpen 𝒜 f, (Proj.isAffineOpen_basicOpen 𝒜 f hf hn).preimage ι, ?_⟩
  exact fun x hx => hcover ⟨x, hx, rfl⟩

end AlgebraicGeometry
