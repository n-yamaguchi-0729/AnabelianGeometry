/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal

/-!
# Descent of the dimension of a connected smooth scheme

After smoothness and connectedness have descended, the constant smooth dimension
is determined on any nonempty scalar extension. Comparing relative dimensions at one point
proves the equality without an additional dimension hypothesis over the base.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.SmoothProperCurve

namespace AlgebraicGeometry

/-- The dimension measured on a nonempty field extension is the dimension of the
same smooth geometrically connected scheme over the original field. -/
theorem smoothOfRelativeDimension_of_connected_scalarExtension
    (K : Type u) [Field K] (L : Type u) [Field L] [Algebra K L]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
    [Smooth f] [GeometricallyConnected f]
    {X' : Scheme.{u}} (x' : X' ⟶ Spec (CommRingCat.of L)) (x₀ : X')
    (n : ℕ) [SmoothOfRelativeDimension n x']
    (e : pullback f (specMap K L) ≅ X')
    (he : e.hom ≫ x' = baseChange K f L) :
    SmoothOfRelativeDimension n f := by
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
  obtain ⟨m, hm⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace f
  have : SmoothOfRelativeDimension m f := hm
  have hbc : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension m) :=
    smoothOfRelativeDimension_isStableUnderBaseChange m
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension m) := by
    apply MorphismProperty.RespectsIso.of_respects_arrow_iso
    intro g h j
    exact hbc.of_isPullback (IsPullback.of_horiz_isIso (CommSq.mk j.inv.w))
  have : SmoothOfRelativeDimension m (baseChange K f L) :=
    hbc.of_isPullback (IsPullback.of_hasPullback f (specMap K L)) hm
  have hi : e.inv ≫ baseChange K f L = x' := by
    rw [← he, Iso.inv_hom_id_assoc]
  have : SmoothOfRelativeDimension m x' := by
    rw [← hi]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (@SmoothOfRelativeDimension m) e.inv (baseChange K f L)).mpr inferInstance
  have eDim : m = n := SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension x' x₀
  exact eDim ▸ hm

end AlgebraicGeometry
