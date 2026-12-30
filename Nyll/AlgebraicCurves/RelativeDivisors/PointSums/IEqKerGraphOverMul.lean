/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IdealProductDivisor
public import StacksFrontier.AlgebraicGeometry.Picard.DivisorDegreeDifference

/-! # Subtracting a point from a relative divisor -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Stacks.Morphisms

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- A point contained in the divisor contributes rank one to the degree.
Stacks Tag 0B9F supplies the residual ideal and its rank. -/
theorem exists_I_eq_ker_graphOver_mul
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] [SmoothOfRelativeDimension 1 f] {r : ℕ}
    {T : Scheme.{u}} {g : T ⟶ S} (D : RelEffCartierDiv f (r + 1) g)
    (a : T ⟶ 𝒞) (ha : a ≫ f = g) (hle : D.I ≤ (graphOver f a ha).ker) :
    ∃ E : RelEffCartierDiv f r g, D.I = (graphOver f a ha).ker * E.I := by
  have := D.finiteLocallyFreeOfRank
  have point : IsFiniteLocallyFreeOfRank
      ((graphOver f a ha).ker.subschemeι ≫ pullback.snd f g) 1 :=
    (ofPoint f a ha).finiteLocallyFreeOfRank
  obtain ⟨J, eq, rank⟩ := exists_isFiniteLocallyFreeOfRank_sub_mul_eq_of_le
    (pullback.snd f g) (graphOver f a ha).ker D.I 1 (r + 1) hle
  rw [Nat.add_sub_cancel] at rank
  exact ⟨ofFiniteLocallyFreeOfRank f g J r rank, eq⟩

end AlgebraicGeometry.RelEffCartierDiv
