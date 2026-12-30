/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealTensorIsoMulModule

/-! # The ideal of a product as a tensor product -/

public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible

theorem nonempty_mul_module_iso_tensor {X : Scheme.{u}} {I J : X.IdealSheafData}
    (_hI : I.IsInvertible) (hJ : J.IsInvertible) :
    Nonempty ((I * J).module ≅ I.module ⊗ J.module) := by
  obtain ⟨μ, _⟩ := tensor_right_cartier I hJ
  exact ⟨μ.symm⟩

end AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible
