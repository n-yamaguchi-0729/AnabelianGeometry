/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.FundamentalGroup.GaloisObjects
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalFundamentalGroup

/-!
# Generating the étale fundamental group from deck groups

A uniform bound for the abstract generators of the deck group of each
finite étale Galois cover gives a bound for the topological generators
of the fundamental group at any geometric base point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.FiniteGeneration

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

universe u

/-- A common bound on the number of generators of all Galois deck groups
also bounds the topological generator number of the étale fundamental group. -/
theorem topologicallyGeneratedByAtMost_fundamentalGroup_of_galoisCovers
    {X : Scheme.{u}} [ConnectedSpace X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) {d : ℕ}
    (h : ∀ (Y : FiniteEtale X) [IsGalois Y], ∃ t : Finset (Aut Y), t.card ≤ d ∧
      Subgroup.closure (t : Set (Aut Y)) = ⊤) :
    TopologicallyGeneratedByAtMost d π₁ᵉᵗ(x) :=
  topologicallyGeneratedByAtMost_aut_of_galoisObjects (fiber x) h

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
