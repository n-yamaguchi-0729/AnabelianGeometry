/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Nyll.SchemeTheory.Morphisms.GeometricallyConnectedDescent
import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget
import StacksFrontier.AlgebraicGeometry.Descent.ProperFpqcLocalAtTarget

/-!
# Finite-type geometry under faithfully flat scalar extension

The existing fpqc descent results apply without a separability assumption and
without requiring the descended scheme to be proper. This is the form needed
for positive-modulus generalized Jacobians.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

/-- Smoothness, separation, quasi-compactness and geometric connectedness descend
along an arbitrary faithfully flat extension of affine bases. -/
theorem smooth_isSeparated_quasiCompact_geometricallyConnected_of_faithfullyFlat_baseChange
    (R : Type u) [CommRing R] (R' : Type u) [CommRing R'] [Algebra R R']
    [Module.FaithfullyFlat R R']
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    {X' : Scheme.{u}} (x' : X' ⟶ Spec (CommRingCat.of R'))
    (hsm : Smooth x') (hsep : IsSeparated x') (hqc : QuasiCompact x')
    (hgc : GeometricallyConnected x')
    (e : pullback f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) ≅ X')
    (he : e.hom ≫ x' = pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Smooth f ∧ IsSeparated f ∧ QuasiCompact f ∧ GeometricallyConnected f := by
  let σ : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R R'))
  have hfaithfullyFlat : (algebraMap R R').FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  obtain ⟨hflat, hsurj⟩ :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R R'))).mpr hfaithfullyFlat
  have hcover : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) σ :=
    ⟨⟨hsurj, hflat⟩, inferInstanceAs
      (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R R'))))⟩
  have onPullback (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (hx : P x') :
      P (pullback.snd f σ) := by
    rw [show pullback.snd f σ = e.hom ≫ x' from he.symm]
    exact (MorphismProperty.cancel_left_of_respectsIso P e.hom x').mpr hx
  have descend (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
      [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] (hx : P x') : P f :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := P)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hcover (onPullback P hx)
  have : MorphismProperty.DescendsAlong (@IsSeparated : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact
  have : MorphismProperty.RespectsIso (@Smooth.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso (@QuasiCompact.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso (@GeometricallyConnected.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact ⟨descend @Smooth hsm, descend @IsSeparated hsep, descend @QuasiCompact hqc,
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @GeometricallyConnected)
      (Q := @Surjective) hsurj (onPullback @GeometricallyConnected hgc)⟩

end AlgebraicGeometry
