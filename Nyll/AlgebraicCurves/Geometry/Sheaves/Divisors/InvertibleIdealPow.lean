/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier

/-! # Powers of invertible ideals -/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- Invertible ideals form a multiplicative submonoid of ideal sheaves. -/
def invertibleSubmonoid (X : Scheme.{u}) : Submonoid X.IdealSheafData where
  carrier := {I | I.IsInvertible}
  one_mem' := isInvertible_top
  mul_mem' := fun h k => IsInvertible.mul h k

theorem IsInvertible.pow {X : Scheme.{u}} {I : X.IdealSheafData}
    (hI : I.IsInvertible) (n : ℕ) : (I ^ n).IsInvertible :=
  (invertibleSubmonoid X).pow_mem (show I ∈ invertibleSubmonoid X from hI) n

end AlgebraicGeometry.Scheme.IdealSheafData
