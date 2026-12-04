/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimension

/-! # Geometry of the actual completed smooth proper curve model -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The literal pullback of the proper curve over the completed valuation
ring has all the normal-integral geometry required for specialization.
This applies to a regular affine base without any boundary condition. -/
theorem smoothProperCurve_baseChange_geometry_of_regular
    {R S : Type u} [CommRing R] [CommRing S] [IsDomain S] [IsRegularRing S]
    (i : R →+* S)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] :
    let b := Spec.map (CommRingCat.ofHom i)
    let f' := pullback.snd f b
    ∃ (_ : IsIntegral (pullback f b : Scheme)),
      IsProper f' ∧ SmoothOfRelativeDimension 1 f' ∧ GeometricallyConnected f' ∧
      GeometricallyIntegral f' ∧ IsNormalIntegral (pullback f b : Scheme) ∧
      IsLocallyNoetherian (pullback f b : Scheme) := by
  intro b f'
  let hCart := IsPullback.of_hasPullback f b
  let : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) hCart inferInstance
  let hDim : SmoothOfRelativeDimension 1 f' :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) hCart inferInstance
  let : Smooth f' := hDim.smooth
  let : GeometricallyConnected f' :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) hCart inferInstance
  let : GeometricallyIntegral f' := Smooth.geometricallyIntegral_of_geometricallyConnected f'
  let : IsIntegral (pullback f b : Scheme) :=
    GeometricallyIntegral.isIntegral_of_isLocallyNoetherian f'
  exact ⟨inferInstance, inferInstance, hDim, inferInstance, inferInstance,
    Smooth.isNormalIntegral_of_isIntegral f', LocallyOfFiniteType.isLocallyNoetherian f'⟩

end AnabelianGeometry.WeightFiltration
