/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionBraiding
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections

/-! # Right scalar multiplication via the braiding -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

/-- Switching a pure tensor places the scalar in the first slot, where
the left unit constraint acts by scalar multiplication. -/
theorem rightUnitor_hom_app_tensorSections {X : Scheme.{u}} {N : X.Modules}
    {U : X.Opens} (n : Γ(N, U)) (g : Γ(X, U)) :
    (ρ_ N).hom.app U (tensorSections (L := N) (M := 𝟙_ X.Modules) n g) = g • n := by
  rw [← braiding_leftUnitor, Hom.comp_app, CategoryTheory.comp_apply]
  refine Eq.trans ?_ (leftUnitor_hom_app_tensorSections g n)
  exact congrArg (fun s : Γ((𝟙_ X.Modules) ⊗ N, U) => (λ_ N).hom.app U s)
    (braiding_hom_app_tensorSections (L := N) (M := 𝟙_ X.Modules) n g)

end AlgebraicGeometry.Scheme.Modules
