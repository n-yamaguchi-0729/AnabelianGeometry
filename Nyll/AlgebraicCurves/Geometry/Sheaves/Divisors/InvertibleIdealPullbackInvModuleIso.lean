/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual
public import Nyll.SchemeTheory.CategoryTheory.MonoidalCategoryIsoTensorIsoTensorUnit
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule

/-! # Pullback of the inverse of an invertible ideal -/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- Contravariance transports the dual along the inverse comparison. -/
theorem IsInvertible.pullback_inverse_of_comparison
    {X Y : Scheme.{u}} {I : X.IdealSheafData} (hI : I.IsInvertible) (f : Y ⟶ X)
    [IsIso (Stacks.Divisors.pullbackIdealSheafComapMap f I)] :
    Nonempty ((Modules.pullback f).obj I.invModule ≅ (I.comap f).invModule) := by
  let e := asIso (Stacks.Divisors.pullbackIdealSheafComapMap f I)
  exact (Modules.IsInvertible.pullback_dual f hI.isInvertible_module).map fun t =>
    t ≪≫ (MonoidalClosed.internalHom.mapIso e.symm.op).app (𝟙_ Y.Modules)

theorem IsInvertible.nonempty_pullback_invModule_iso
    {X X' : Scheme.{u}} (f : X' ⟶ X) {I : X.IdealSheafData} (hI : I.IsInvertible)
    (hI' : (I.comap f).IsInvertible) :
    Nonempty ((Modules.pullback f).obj I.invModule ≅ (I.comap f).invModule) := by
  have := IsInvertible.isIso_pullbackModuleComparison f hI hI'
  exact hI.pullback_inverse_of_comparison f

end AlgebraicGeometry.Scheme.IdealSheafData
