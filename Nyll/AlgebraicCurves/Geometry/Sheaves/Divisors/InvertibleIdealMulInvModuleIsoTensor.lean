/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulModuleIsoTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDualTensor
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify

/-! # Dualizing multiplication of invertible ideals -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.IdealSheafData

theorem IsInvertible.nonempty_mul_invModule_iso_tensor {X : Scheme.{u}}
    {I J : X.IdealSheafData} (hI : I.IsInvertible) (hJ : J.IsInvertible) :
    Nonempty ((I * J).invModule ≅ I.invModule ⊗ J.invModule) := by
  obtain ⟨mul⟩ := hI.nonempty_mul_module_iso_tensor hJ
  exact (hI.isInvertible_module.dual_tensor hJ.isInvertible_module).map
    (fun split => Modules.dualMapIso mul ≪≫ split)

end AlgebraicGeometry.Scheme.IdealSheafData
