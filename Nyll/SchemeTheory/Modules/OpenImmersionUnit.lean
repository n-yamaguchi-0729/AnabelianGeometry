/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.RestrictUnit

/-!
# Pullback-pushforward units on the image of an open immersion

The unit is bijective on sections over opens contained in the image of the immersion.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_unit_app_of_le_opensRange

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

theorem _root_.AlgebraicGeometry.Scheme.Modules.bijective_unit_app_of_le_opensRange
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (N : X.Modules)
    (V : X.Opens) (hV : V ≤ j.opensRange) :
    Function.Bijective (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app N).app V) := by
  let adj := pullbackPushforwardAdjunction j
  let adj' := restrictAdjunction j
  let comparison := (pushforward j).mapIso ((adj.leftAdjointUniq adj').app N)
  have : IsIso (comparison.hom.app V) :=
    Stacks.AlgebraicGeometry.RestrictUnit.isIso_iso_hom_app comparison V
  have : IsIso ((adj.unit.app N).app V ≫ comparison.hom.app V) := by
    rw [← Hom.comp_app]
    change IsIso ((adj.unit.app N ≫ (pushforward j).map
      ((adj.leftAdjointUniq adj').hom.app N)).app V)
    rw [Adjunction.unit_leftAdjointUniq_hom_app]
    exact Stacks.AlgebraicGeometry.RestrictUnit.isIso_restrictAdjunction_unit_app_app j N hV
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    (IsIso.of_isIso_comp_right ((adj.unit.app N).app V) (comparison.hom.app V))

end AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_unit_app_of_le_opensRange
end ProofImplementation
