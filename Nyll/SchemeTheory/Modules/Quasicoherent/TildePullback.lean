/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTilde
public import StacksFrontier.AlgebraicGeometry.PullbackTildeComp

/-! # The affine pullback comparison on associated modules

The component at a module uses the Stacks comparison. Its unit and composition laws
are `pullbackTildeIso_hom_app_unit_toOpen` and `pullbackTildeIso_hom_app_comp`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

section

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Pullback of the associated module along a map of spectra. -/
def tilde.pullbackSpecIso (M : ModuleCat.{u} R) :
    (Scheme.Modules.pullback (Spec.map φ)).obj (tilde M) ≅
      tilde ((ModuleCat.extendScalars φ.hom).obj M) :=
  (pullbackTildeIso R S φ).app M

end

end AlgebraicGeometry
