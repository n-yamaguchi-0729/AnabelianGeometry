/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/-
NYLL credit covers local additions and compilation.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Nyll.SchemeTheory.RingTheory.RegularLocal.RegularLocalDomain

import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen

/-!
# Integrality of connected smooth schemes over a field
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- A nonempty preconnected scheme smooth over a field is integral. -/
theorem isIntegral_of_smooth_of_preconnectedSpace
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [Smooth f] [PreconnectedSpace X] [Nonempty X] : IsIntegral X := by
  have : ConnectedSpace X := { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
  exact Stacks.Chow.isIntegral_of_connectedSpace_of_smooth f

/-- The irreducible component of a smooth point over a field is an open neighborhood. -/
theorem Smooth.exists_isOpen_isIrreducible_nhd
    {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of k)) [Smooth f] (y : ↥Y) :
    ∃ Ω : Y.Opens, y ∈ Ω ∧ IsIrreducible (Ω : Set ↥Y) :=
  ⟨⟨irreducibleComponent y, (Stacks.Chow.isClopen_irreducibleComponent_of_smooth f y).isOpen⟩,
    mem_irreducibleComponent, isIrreducible_irreducibleComponent⟩

end AlgebraicGeometry
