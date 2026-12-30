/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Essential finite type for finite extensions of simple intermediate fields -/

@[expose] public section

namespace AlgebraicCurve

open IntermediateField

/-- A field finite over a simple intermediate field is essentially of finite type over the base. -/
theorem essFiniteType_of_finiteDimensional_adjoin_simple {K F : Type*} [Field K] [Field F]
    [Algebra K F] {x : F} (hfd : FiniteDimensional K⟮x⟯ F) : Algebra.EssFiniteType K F := by
  have := hfd
  have : Finite ({x} : Set F) := (Set.finite_singleton x).to_subtype
  have : Algebra.EssFiniteType K⟮x⟯ F := Algebra.EssFiniteType.of_finiteType _ _
  exact Algebra.EssFiniteType.comp K K⟮x⟯ F

theorem essFiniteType_of_transcendental_of_finiteDimensional {K F : Type*} [Field K] [Field F]
    [Algebra K F] {x : F} (_htr : Transcendental K x) (hfd : FiniteDimensional K⟮x⟯ F) :
    Algebra.EssFiniteType K F :=
  essFiniteType_of_finiteDimensional_adjoin_simple hfd

end AlgebraicCurve
