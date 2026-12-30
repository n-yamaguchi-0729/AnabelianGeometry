/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.AlgebraicGeometry.Scheme.SectionsAlgebraOverBase

/-! The structure-presheaf map and section algebra induced by a morphism to an affine scheme. -/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

noncomputable section

/-- The morphism from the constant base ring presheaf to the structure presheaf induced by f. -/
def constToPresheaf : (Functor.const (X.Opens)ᵒᵖ).obj (CommRingCat.of A) ⟶ X.presheaf where
  app U := f.sectionsRingMap U.unop
  naturality _ _ i := by
    erw [Functor.const_obj_map, Category.id_comp]
    exact (f.sectionsRingMap_comp_map i).symm

/-- The base ring algebra structure on local sections induced by f. -/
@[reducible] def sectionsAlgebra (U : X.Opens) : Algebra A Γ(X, U) :=
  (f.sectionsRingMap U).hom.toAlgebra

end

end AlgebraicGeometry.Scheme.Hom
