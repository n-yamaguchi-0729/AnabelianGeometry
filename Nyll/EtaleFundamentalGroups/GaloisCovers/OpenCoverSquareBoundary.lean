/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.PerfectOpenCoverSquare

/-! # Surjectivity of a finite extension from a dense open -/

@[expose] public section

universe uGeom

open CategoryTheory AlgebraicGeometry

namespace EtaleFundamentalGroups

/-- A finite extension of a surjective map over a dense open is surjective. -/
theorem surjective_finite_extension_of_open_square
    {X Y M N : Scheme.{uGeom}} [IsIntegral M] [Nonempty X]
    (j : X ⟶ M) [IsOpenImmersion j]
    (f : Y ⟶ X) (hf : Function.Surjective f)
    (k : Y ⟶ N) (d : N ⟶ M) [IsFinite d]
    (hsquare : k ≫ d = f ≫ j) : Function.Surjective d := by
  have hj : DenseRange j :=
    j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j
  have hsub : Set.range j ⊆ Set.range d := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hf x
    refine ⟨k y, ?_⟩
    have h := congrArg (fun q => q y) hsquare
    change d (k y) = j (f y) at h
    rw [hy] at h
    exact h
  intro y
  have hy : y ∈ closure (Set.range d) := (hj.mono hsub) y
  rw [d.isClosedMap.isClosed_range.closure_eq] at hy
  exact hy

end EtaleFundamentalGroups
