/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionDVRStalkIsClosed

/-!
# Discrete valuation stalks along a section

A section of an integral smooth curve over a field determines a closed point whose stalk
is a discrete valuation ring.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- The stalk at a section of an integral smooth curve over a field is a discrete valuation ring. -/
theorem SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_section
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [SmoothOfRelativeDimension 1 f]
    (p : Spec (CommRingCat.of k) ⟶ X) (hp : p ≫ f = 𝟙 _) :
    IsDiscreteValuationRing (X.presheaf.stalk (p.base (IsLocalRing.closedPoint k))) := by
  let : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id f p hp
  let y : (Spec (CommRingCat.of k) : Scheme.{u}) := IsLocalRing.closedPoint k
  have hy : IsClosed ({y} : Set (Spec (CommRingCat.of k) : Scheme.{u})) :=
    IsLocalRing.isClosed_singleton_closedPoint k
  have hx := p.isClosedEmbedding.isClosedMap {y} hy
  rw [Set.image_singleton] at hx
  exact SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed f (p y) hx


end AlgebraicGeometry
