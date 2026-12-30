/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Nyll.SchemeTheory.Morphisms.GeometricDescent

/-! # Geometric connectedness descends along surjective base changes -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- Geometric connectedness descends along all surjective morphisms. -/
instance GeometricallyConnected.descendsAlong_surjective :
    MorphismProperty.DescendsAlong (@GeometricallyConnected : MorphismProperty Scheme.{u})
      (@Surjective : MorphismProperty Scheme.{u}) := by
  rw [GeometricallyConnected.eq_geometrically]
  exact geometrically_descendsAlong_surjective (ConnectedSpace ·) (fun X _ p _ _ hp ↦ by
    have : ConnectedSpace X := hp
    exact p.surjective.connectedSpace p.continuous)

/-- A surjective base change detects geometrically connected fibres. -/
theorem GeometricallyConnected.of_pullback_snd {X S S' : Scheme.{u}} (f : X ⟶ S) (σ : S' ⟶ S)
    [Surjective σ] [hgc : GeometricallyConnected (pullback.snd f σ)] : GeometricallyConnected f :=
  MorphismProperty.of_pullback_snd_of_descendsAlong (P := @GeometricallyConnected)
    (Q := @Surjective) (inferInstanceAs (Surjective σ)) hgc

/-- A surjective morphism induces surjections of all base-changed fibres. -/
theorem GeometricallyConnected.of_comp_of_surjective {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [GeometricallyConnected (f ≫ g)] [Surjective f] :
    GeometricallyConnected g := by
  apply (geometricallyConnected_iff g).mpr
  refine geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ k => ?_
  let e := pullbackRightPullbackFstIso g k f
  have hc : ConnectedSpace ↥(pullback (f ≫ g) k) :=
    pullback_of_geometrically
      (GeometricallyConnected.geometrically_connectedSpace (f := f ≫ g)) K k
  have : ConnectedSpace ↥(pullback f (pullback.fst g k)) :=
    e.hom.homeomorph.connectedSpace_iff.mpr hc
  let p := pullback.snd f (pullback.fst g k)
  exact p.surjective.connectedSpace p.continuous

end AlgebraicGeometry
