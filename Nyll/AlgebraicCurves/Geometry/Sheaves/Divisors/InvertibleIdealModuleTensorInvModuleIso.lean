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
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoEvAppTensorUnit

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule

/-! # Pairing an invertible ideal with its inverse -/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

theorem IsInvertible.nonempty_module_tensor_invModule_iso
    {X : Scheme.{u}} {I : X.IdealSheafData} (hI : I.IsInvertible) :
    Nonempty (I.module ⊗ I.invModule ≅ 𝟙_ X.Modules) ∧
      Nonempty (I.invModule ⊗ I.module ≅ 𝟙_ X.Modules) := by
  have rank := (Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mpr hI.isInvertible_module
  have pair := (I.inverse_pair rank).2
  exact ⟨pair, pair.map fun e => (β_ I.invModule I.module) ≪≫ e⟩

end AlgebraicGeometry.Scheme.IdealSheafData
