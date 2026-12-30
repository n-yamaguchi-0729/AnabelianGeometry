/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.LocalGeometry.ConnectedDomainStalks
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-!
# Smooth geometrically connected morphisms are geometrically integral

Every field-valued base change is smooth over a field and connected,
so it is integral.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- Every smooth geometrically connected morphism is geometrically integral. -/
theorem Smooth.geometricallyIntegral_of_geometricallyConnected
    {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] [GeometricallyConnected f] :
    GeometricallyIntegral f := by
  constructor
  intro K _ x P fst p h
  let : Smooth p := MorphismProperty.of_isPullback h inferInstance
  let : ConnectedSpace P :=
    GeometricallyConnected.geometrically_connectedSpace (f := f) x fst p h
  exact isIntegral_of_smooth_of_preconnectedSpace p

end AlgebraicGeometry
