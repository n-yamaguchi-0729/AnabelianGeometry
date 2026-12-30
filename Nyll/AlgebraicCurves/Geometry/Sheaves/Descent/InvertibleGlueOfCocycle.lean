/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Descent.GlueOfCocycle
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.InvertibleModuleFrameCriterion

/-! Gluing invertible modules from cocycle data. -/


@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem isInvertible_glueOfCocycle {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}
    (hU : ⨆ i, U i = ⊤) (c : UnitCocycle U) : IsInvertible (glueOfCocycle c) :=
  isInvertible_of_frameCover U hU (glueFrame c) (isFrameOn_glueFrame c)

end AlgebraicGeometry.Scheme.Modules
