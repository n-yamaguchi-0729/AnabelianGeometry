/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.SchemeTheory.Modules.Invertible.Invertible

/-! # The inverse module of an invertible ideal -/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- Rank one of the ideal module suffices for both the local models of
the inverse and its global pairing with the ideal. -/
theorem inverse_pair {X : Scheme.{u}} (I : X.IdealSheafData)
    (rank : Modules.IsLocallyFreeOfRank 1 I.module) :
    Modules.IsInvertible I.invModule ∧ Nonempty (I.module ⊗ I.invModule ≅ 𝟙_ X.Modules) :=
  Modules.IsInvertible.dual ((Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mp rank)

theorem IsInvertible.isInvertible_invModule {X : Scheme.{u}} {I : X.IdealSheafData}
    (hI : I.IsInvertible) : Modules.IsInvertible I.invModule :=
  (I.inverse_pair ((Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mpr
    hI.isInvertible_module)).1

end AlgebraicGeometry.Scheme.IdealSheafData
