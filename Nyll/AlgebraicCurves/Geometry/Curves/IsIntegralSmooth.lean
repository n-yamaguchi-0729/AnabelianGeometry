/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral

/-!
# Integrality of a smooth geometrically connected scheme over a field
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A smooth geometrically connected scheme over an algebraically closed field is integral. -/
theorem isIntegral_of_smooth_of_geometricallyConnected
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    (hsm : Smooth t) (hgc : GeometricallyConnected t)
    (e : Spec (CommRingCat.of k) ⟶ X) (_he : e ≫ t = 𝟙 _) :
    IsIntegral X := by
  let : Smooth t := hsm
  let : GeometricallyConnected t := hgc
  let : GeometricallyIntegral t := Smooth.geometricallyIntegral_of_geometricallyConnected t
  exact GeometricallyIntegral.isIntegral_of_subsingleton t

end AlgebraicGeometry
