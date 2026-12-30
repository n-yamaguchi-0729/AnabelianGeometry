/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.IEqKerGraphOverMul
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleComap
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.EffectiveCartierInvertibility

/-! # Invertible ideals of finite flat divisors on smooth curves -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

open Stacks.Morphisms

theorem isInvertible_I_of_smooth_projection {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S}
    {r : ℕ} {T : Scheme.{u}} {g : T ⟶ S}
    [IsSeparated (pullback.snd f g)] [SmoothOfRelativeDimension 1 (pullback.snd f g)]
    (D : RelEffCartierDiv f r g) : D.I.IsInvertible := by
  have := D.finiteLocallyFreeOfRank
  have : IsFiniteLocallyFree (D.I.subschemeι ≫ pullback.snd f g) :=
    IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ r
  have cartier := isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree (pullback.snd f g) D.I
  apply Scheme.IdealSheafData.IsEffectiveCartier.isInvertible
  intro x
  obtain ⟨V, hx, a, ha, e⟩ := Stacks.CartierAffineLocal.exists_affineOpen_isRegular D.I cartier.1 x
  exact ⟨V, hx, a, ha, e⟩

theorem isInvertible_I {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S}
    [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {r : ℕ} {T : Scheme.{u}} {g : T ⟶ S} (D : RelEffCartierDiv f r g) : D.I.IsInvertible :=
  isInvertible_I_of_smooth_projection D

end AlgebraicGeometry.RelEffCartierDiv
