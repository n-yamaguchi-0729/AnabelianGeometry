/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.CupTensorSheaves
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
import StacksFrontier.CategoryTheory.Sites.MonoidalPreadditive

/-!
# The Stacks monoidal preadditive instance for étale module sheaves
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

namespace EtaleCohomology.ModuleTensor

variable (X : Scheme.{u}) (R : Type u) [CommRing R]

/-- The actual sheafified tensor respects the original addition and
zero on module-sheaf morphisms in each variable. -/
scoped instance monoidalPreadditive :
    MonoidalPreadditive (Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :=
  CategoryTheory.Sheaf.monoidalPreadditive (A := ModuleCat.{u} R) X.smallEtaleTopology

end EtaleCohomology.ModuleTensor
