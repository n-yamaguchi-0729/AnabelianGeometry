/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
public import StacksFrontier.AlgebraicGeometry.Picard.DivisorDegreeSum

/-! # Degrees of products of ideals on a smooth relative curve -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Stacks.Morphisms

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- Stacks Tag 0B9E applied over the test scheme. -/
theorem exists_I_eq_mul
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {r s : ℕ} {T : Scheme.{u}} {g : T ⟶ S}
    (D : RelEffCartierDiv f r g) (E : RelEffCartierDiv f s g) :
    ∃ F : RelEffCartierDiv f (r + s) g, F.I = D.I * E.I := by
  have := D.finiteLocallyFreeOfRank
  have := E.finiteLocallyFreeOfRank
  exact ⟨ofFiniteLocallyFreeOfRank f g (D.I * E.I) (r + s)
    (isFiniteLocallyFreeOfRank_mul (pullback.snd f g) D.I E.I r s), rfl⟩

end AlgebraicGeometry.RelEffCartierDiv
