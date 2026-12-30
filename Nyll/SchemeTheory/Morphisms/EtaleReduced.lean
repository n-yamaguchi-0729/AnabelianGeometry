/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Etale.Field
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres

/-!
# Reducedness of etale morphisms

An etale morphism is smooth, so its fibres are geometrically reduced by
Stacks Tag 056T. Mathlib's flat descent theorem then gives reducedness of
the source over a locally Noetherian reduced base.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- An etale morphism of schemes is geometrically reduced. -/
theorem Etale.geometricallyReduced
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    GeometricallyReduced f :=
  AlgebraicGeometry.geometricallyReduced_of_smooth f

/-- The source of an etale morphism over a locally Noetherian reduced scheme
is reduced. -/
theorem Etale.isReduced_of_isLocallyNoetherian
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    [IsReduced Y] [IsLocallyNoetherian Y] : IsReduced X := by
  let : GeometricallyReduced f := Etale.geometricallyReduced f
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f

end AlgebraicGeometry
