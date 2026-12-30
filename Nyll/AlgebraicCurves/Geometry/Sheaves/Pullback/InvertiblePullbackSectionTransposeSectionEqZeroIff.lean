/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoEvAppTensorUnit

/-! # Pullback detects vanishing of a transposed section -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsInvertible_isIso_ev_app_tensorUnit
open Scheme_Modules_IsInvertible_isIso_ev_app_tensorUnit.AlgebraicGeometry.Scheme.Modules.CoevAux

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

theorem pullbackSection_transposeSection_eq_zero_iff
    {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) {X M : Y.Modules} (hX : Scheme.Modules.IsInvertible X) (φ :
        X ⟶ M)
    (s : 𝟙_ Y.Modules ⟶ M ⊗ Scheme.Modules.tensorDual X)
    (hs : (ihom.ev X).app (𝟙_ Y.Modules) ≫ s = φ ▷ Scheme.Modules.tensorDual X) :
    Scheme.Modules.pullbackUnitHom g s = 0 ↔ (Scheme.Modules.pullback g).map φ = 0 := by
  let F := Modules.pullback g
  let D := Modules.tensorDual X
  have : IsIso ((ihom.ev X).app (𝟙_ Y.Modules)) := hX.isIso_ev_app_tensorUnit
  have mapped : F.map ((ihom.ev X).app (𝟙_ Y.Modules)) ≫ F.map s =
      F.map (φ ▷ D) := (F.map_comp _ _).symm.trans (congrArg F.map hs)
  erw [pullbackUnitHom_def, Preadditive.IsIso.comp_left_eq_zero]
  change F.map s = 0 ↔ F.map φ = 0
  rw [← Preadditive.IsIso.comp_left_eq_zero (F.map ((ihom.ev X).app (𝟙_ Y.Modules))) (F.map s),
    mapped, Functor.Monoidal.map_whiskerRight, Preadditive.IsIso.comp_left_eq_zero,
    Preadditive.IsIso.comp_right_eq_zero]
  exact whiskerRight_eq_zero_iff (hX.dual.1.pullback g) _

end AlgebraicGeometry.Scheme.Modules.IsInvertible
