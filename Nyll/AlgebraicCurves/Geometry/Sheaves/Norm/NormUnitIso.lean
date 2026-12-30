/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.InvertibleNorm
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoEvAppTensorUnit

/-! # The canonical unit evaluation of the norm -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem isIso_normModuleUnitEval {X Y : Scheme.{u}} (π : X ⟶ Y)
    [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (d : ℕ) (hd : ∀ y : Y, π.finrank y = d) : IsIso (normModuleUnitEval π d) :=
  ((IsInvertible.unit X).det_pushforward π d hd).isIso_ev_app_tensorUnit

theorem nonempty_normModule_unit_iso {X Y : Scheme.{u}} (π : X ⟶ Y)
    [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (d : ℕ) (hd : ∀ y : Y, π.finrank y = d) :
    Nonempty (normModule π d (𝟙_ X.Modules) ≅ 𝟙_ Y.Modules) := by
  have : IsIso (normModuleUnitEval π d) := isIso_normModuleUnitEval π d hd
  exact ⟨asIso (normModuleUnitEval π d)⟩

end AlgebraicGeometry.Scheme.Modules
