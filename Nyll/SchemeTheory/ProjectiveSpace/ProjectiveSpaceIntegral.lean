/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.BaseChange
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Integrality of the actual projective-space scheme

Apply the Stacks integrality theorem after base change to each field.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HomogeneousLocalization
open AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_isPullback_map.AlgebraicGeometry.ProjSpace

namespace AlgebraicGeometry.ProjSpace

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The literal structure morphism is geometrically integral because its
pullback over every field is the same projective-space construction. -/
theorem projectiveSpace_geometricallyIntegral
    (R : Type u) [CommRing R] (n : ℕ) : GeometricallyIntegral (π R n) := by
  rw [GeometricallyIntegral.eq_geometrically, geometrically_iff_of_commRing]
  intro K _ _ Y fst snd h
  let := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj K n
  let : IsIntegral
      (pullback (π R n) (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :=
    IsIntegral.of_isIso (isPullback_map R K n).isoPullback.hom
  exact IsIntegral.of_isIso h.isoPullback.inv

end AlgebraicGeometry.ProjSpace
