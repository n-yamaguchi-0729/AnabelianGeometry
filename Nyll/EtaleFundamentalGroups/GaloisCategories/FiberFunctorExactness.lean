/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Galois.Equivalence
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategories.Defs
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategories.ContActionForget
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import Mathlib.CategoryTheory.Galois.Decomposition
import Mathlib.CategoryTheory.Limits.FintypeCat
public import Nyll.EtaleFundamentalGroups.ContinuousActions.FiniteLimitsAndColimits

/-!
# Exactness of fiber functors

Fiber functors from Galois categories preserve finite colimits.  This follows
from the equivalence with finite continuous actions and exactness of the
underlying-set functor on those actions.
-/

@[expose] public section

universe u₁ u₂ w

noncomputable section

open CategoryTheory Limits
open scoped FintypeCatDiscrete

namespace CategoryTheory.PreGaloisCategory.FiberFunctor

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
variable (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]

/-- A fiber functor from a Galois category preserves finite colimits. -/
noncomputable instance preservesFiniteColimits :
    PreservesFiniteColimits F := by
  let E := functorToContAction F
  let U := forget₂ (ContAction FintypeCat.{w} (Aut F)) FintypeCat
  have : PreservesFiniteColimits (E ⋙ U) := by
    apply comp_preservesFiniteColimits
  exact preservesFiniteColimits_of_natIso (CategoryTheory.actionForgetFinIso F)

/-- The set-valued functor attached to a Mathlib fibre functor satisfies the
Stacks axioms. Transport finite colimits from finite continuous actions. -/
theorem isGaloisCategory_incl : CategoryTheory.IsGaloisCategory (F ⋙ FintypeCat.incl) where
  hasFiniteLimits := inferInstance
  hasFiniteColimits := {
    out _ _ _ := Adjunction.hasColimitsOfShape_of_equivalence (functorToContAction F) }
  exists_finite_coproduct_connected X := by
    obtain ⟨ι, A, i, colimit, connected, finite⟩ := has_decomp_connected_components X
    exact ⟨ι, A, i, colimit, finite, connected⟩
  finite_obj X := inferInstanceAs (Finite (F.obj X))
  reflectsIsomorphisms := inferInstance
  exact := ⟨comp_preservesFiniteLimits F FintypeCat.incl,
    comp_preservesFiniteColimits F FintypeCat.incl⟩

end CategoryTheory.PreGaloisCategory.FiberFunctor
