/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Nyll.SchemeTheory.Morphisms.GeometricallyConnectedDescent
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import StacksFrontier.AlgebraicGeometry.Descent.ProperFpqcLocalAtTarget

/-!
# Geometric properties descend along a faithfully flat affine base change

Flatness, surjectivity and quasi-compactness are the only hypotheses used.
In particular inseparable finite extensions of fields are covered.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

/-- Smoothness, properness and geometric connectedness descend along any faithfully
flat change of affine base. -/
theorem smooth_isProper_geometricallyConnected_of_faithfullyFlat_baseChange
    (R : Type u) [CommRing R] (R' : Type u) [CommRing R'] [Algebra R R']
    [Module.FaithfullyFlat R R']
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) {X' : Scheme.{u}} (x' : X' ⟶ Spec
      (CommRingCat.of R'))
    (hsm : Smooth x') (hpr : IsProper x') (hgc : GeometricallyConnected x')
    (e : pullback f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) ≅ X')
    (he : e.hom ≫ x' = pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Smooth f ∧ IsProper f ∧ GeometricallyConnected f := by
  let σ : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R R'))
  let Q : MorphismProperty Scheme.{u} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  let P : MorphismProperty Scheme.{u} := @Smooth ⊓ @IsProper ⊓ @GeometricallyConnected
  have hcover : Q σ := by
    obtain ⟨hflat, hsurj⟩ := (flat_and_surjective_SpecMap_iff
      (CommRingCat.ofHom (algebraMap R R'))).mpr
        (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
    exact ⟨⟨hsurj, hflat⟩, inferInstanceAs
      (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R R'))))⟩
  have : MorphismProperty.DescendsAlong (@IsProper : MorphismProperty Scheme.{u}) Q :=
    isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact
  have : MorphismProperty.DescendsAlong (@GeometricallyConnected : MorphismProperty Scheme.{u}) Q :=
    MorphismProperty.DescendsAlong.of_le fun _ _ _ h => h.1.1
  have : MorphismProperty.DescendsAlong (@Smooth ⊓ @IsProper : MorphismProperty Scheme.{u}) Q :=
    MorphismProperty.DescendsAlong.inf
  have : P.DescendsAlong Q := MorphismProperty.DescendsAlong.inf
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@GeometricallyConnected : MorphismProperty Scheme.{u}) :=
    GeometricallyConnected.eq_geometrically ▸ inferInstance
  have : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme.{u}) :=
    smooth_isStableUnderBaseChange.respectsIso
  have : P.RespectsIso :=
    @MorphismProperty.RespectsIso.inf _ _ _ _
      (MorphismProperty.RespectsIso.inf (@Smooth : MorphismProperty Scheme.{u}) @IsProper)
      hbc.respectsIso
  have hPullback : P (pullback.snd f σ) := by
    rw [show pullback.snd f σ = e.hom ≫ x' from he.symm,
      MorphismProperty.cancel_left_of_respectsIso P e.hom x']
    exact ⟨⟨hsm, hpr⟩, hgc⟩
  obtain ⟨⟨hSmooth, hProper⟩, hConnected⟩ :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := P) (Q := Q) hcover hPullback
  exact ⟨hSmooth, hProper, hConnected⟩

end AlgebraicGeometry
