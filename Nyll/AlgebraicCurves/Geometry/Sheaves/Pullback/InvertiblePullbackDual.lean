/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.SheafificationMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PresheafPullbackMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDualTensor

/-! # Pullback of duals of line bundles -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.pullback_dual {X Y : Scheme.{u}} (f : X ⟶ Y) {L : Y.Modules}
    (hL : IsInvertible L) :
    Nonempty ((Modules.pullback f).obj (Modules.tensorDual L) ≅
      Modules.tensorDual ((Modules.pullback f).obj L)) := by
  obtain ⟨pair⟩ := hL.dual.2
  exact Nonempty.map Iso.symm ((hL.pullback f).dualIsoOfPairing
    ((pullbackTensorObjIso f L (Modules.tensorDual L)).symm ≪≫
      (Modules.pullback f).mapIso pair ≪≫ pullbackTensorUnitObjIso f))

end AlgebraicGeometry.Scheme.Modules
