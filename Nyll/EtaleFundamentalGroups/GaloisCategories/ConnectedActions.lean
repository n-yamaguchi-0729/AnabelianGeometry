/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Galois.Action
import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberFunctorExactness
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FunctorsHomomorphisms.Comparison

/-!
# Connected objects and transitive fiber actions

For a fiber functor on a Galois category, an object with nonempty fiber is
connected if the canonical fundamental-group action on its fiber is
pretransitive.
-/

@[expose] public section

universe u₁ u₂ w

open CategoryTheory

namespace CategoryTheory.PreGaloisCategory

open Limits _root_.CategoryTheory.Functor

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
variable (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]

/-- An object with nonempty fiber is connected if the canonical `Aut F`-action
on its fiber is pretransitive. -/
theorem FiberFunctor.isConnected_of_isPretransitive
    (X : C) [Nonempty (F.obj X)]
    [MulAction.IsPretransitive (Aut F) (F.obj X)] :
    IsConnected X := by
  have : CategoryTheory.IsGaloisCategory (setValuedFiberFunctor F) :=
    FiberFunctor.isGaloisCategory_incl F
  exact CategoryTheory.isConnected_of_fiber_pretransitive F X

end CategoryTheory.PreGaloisCategory
