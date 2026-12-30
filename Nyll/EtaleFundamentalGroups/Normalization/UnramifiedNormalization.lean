/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Normalization.Normal
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkFlat
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkStructure
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.Etale.Descent
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import Nyll.SchemeTheory.Normalization.FiniteSeparable
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Descent of unramifiedness along a pointed étale stalk

The comparison works for arbitrary extensions of the function field.
The finite extension criteria use [Tag 0BTF](https://stacks.math.columbia.edu/tag/0BTF)
and [Tag 0BQK](https://stacks.math.columbia.edu/tag/0BQK).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

namespace EtaleFundamentalGroups

universe u

/-- Unramifiedness over the actual local ring is equivalent to unramifiedness
over its constructed pointed étale stalk. Faithful flatness of the actual
structure map supplies descent, and pullback pasting compares the literal
scheme morphisms. The residue-field point gives the ordinary henselization;
a separably closed geometric point gives the strict henselization. Thus this
supplies `(5) ↔ (6)` and `(5) ↔ (7)` in Tag 0BTF. No finite-presentation,
separability, Galois, or Noetherian premise is added. -/
theorem unramified_normalization_stalk_iff_geometricStalk
    (X : Scheme.{u}) [IsIntegral X]
    (L : Type u) [Field L] [Algebra X.functionField L]
    (x : X) {Ω : Type u} [Field Ω]
    (φ : X.presheaf.stalk x →+* Ω) [IsLocalHom φ] :
    (FormallyUnramified (pullback.snd
        (X.genericExtensionMorphism L).fromNormalization (X.fromSpecStalk x)) ∧
      LocallyOfFiniteType (pullback.snd
        (X.genericExtensionMorphism L).fromNormalization (X.fromSpecStalk x))) ↔
    (FormallyUnramified (pullback.snd
        (X.genericExtensionMorphism L).fromNormalization
        (Spec.map (CommRingCat.ofHom (StrictHenselian.geometricStalkStructureMap φ)) ≫
          X.fromSpecStalk x)) ∧
      LocallyOfFiniteType (pullback.snd
        (X.genericExtensionMorphism L).fromNormalization
        (Spec.map (CommRingCat.ofHom (StrictHenselian.geometricStalkStructureMap φ)) ≫
          X.fromSpecStalk x))) := by
  let f := (X.genericExtensionMorphism L).fromNormalization
  let b := X.fromSpecStalk x
  let a := Spec.map (CommRingCat.ofHom (StrictHenselian.geometricStalkStructureMap φ))
  let P : MorphismProperty Scheme.{u} := @FormallyUnramified ⊓ @LocallyOfFiniteType
  have : MorphismProperty.IsStableUnderBaseChange
      (@FormallyUnramified : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.isStableUnderBaseChange
      RingHom.FormallyUnramified.isStableUnderBaseChange
  have : P.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  have : MorphismProperty.DescendsAlong
      (@FormallyUnramified : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    HasRingHomProperty.descendsAlong_flat
      RingHom.FormallyUnramified.codescendsAlong_faithfullyFlat
  have : P.RespectsIso :=
    inferInstanceAs (MorphismProperty.RespectsIso
      ((@FormallyUnramified : MorphismProperty Scheme.{u}) ⊓ @LocallyOfFiniteType))
  have : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    MorphismProperty.DescendsAlong.inf
  have ha : Flat a ∧ Surjective a :=
    (flat_and_surjective_SpecMap_iff
      (CommRingCat.ofHom (StrictHenselian.geometricStalkStructureMap φ))).mpr
        (StrictHenselian.geometricStalkStructureMap_faithfullyFlat φ)
  have hdescent : P (pullback.snd (pullback.snd f b) a) ↔ P (pullback.snd f b) :=
    MorphismProperty.pullback_snd_iff (P := P)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      ⟨⟨ha.2, ha.1⟩, inferInstance⟩
  let e := pullbackLeftPullbackSndIso f b a
  have hpaste : P (pullback.snd (pullback.snd f b) a) ↔
      P (pullback.snd f (a ≫ b)) := by
    rw [← pullbackLeftPullbackSndIso_hom_snd f b a]
    exact P.cancel_left_of_respectsIso e.hom (pullback.snd f (a ≫ b))
  exact hdescent.symm.trans hpaste

end EtaleFundamentalGroups
