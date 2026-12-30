/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Geometrically.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.MorphismProperty.Descent

/-!
# Descent of geometric properties

A property of schemes that descends along flat surjective morphisms can be
tested fibrewise after any surjective base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- A geometric property descends along surjective morphisms if the underlying
property descends along flat surjective morphisms. A residue field of a point
over each field-valued test point provides the flat surjective comparison. -/
theorem geometrically_descendsAlong_surjective (P : ObjectProperty Scheme.{u})
    [P.IsClosedUnderIsomorphisms]
    (descend : ∀ ⦃X Y : Scheme.{u}⦄ (g : X ⟶ Y) [Flat g] [Surjective g], P X → P Y) :
    (geometrically P).DescendsAlong (@Surjective : MorphismProperty Scheme.{u}) where
  of_isPullback {A X Y S fst snd σ f} h hσ hfst := by
    have : Surjective σ := hσ
    have : (geometrically P).RespectsIso := by
      rw [geometrically_eq_universally]
      exact MorphismProperty.universally_respectsIso _
    have hCover : geometrically P (pullback.snd f σ) := by
      apply ((geometrically P).cancel_left_of_respectsIso h.flip.isoPullback.hom
        (pullback.snd f σ)).mp
      rw [h.flip.isoPullback_hom_snd]
      exact hfst
    apply (geometrically_iff_of_isClosedUnderIsomorphisms (P := P) (f := f)).mpr
    intro K _ y
    obtain ⟨z, _⟩ := (pullback.fst y σ).surjective default
    let K' : Type u := (pullback y σ).residueField z
    let point : Spec (.of K') ⟶ pullback y σ := (pullback y σ).fromSpecResidueField z
    let a : Spec (.of K') ⟶ Spec (.of K) := point ≫ pullback.fst y σ
    let b : Spec (.of K') ⟶ X := point ≫ pullback.snd y σ
    have hab : b ≫ σ = a ≫ y := by
      simp only [a, b, Category.assoc, pullback.condition]
    have : Flat a := by
      rw [← Spec.map_preimage a, Flat.SpecMap_iff]
      exact RingHom.Flat.of_isField (Field.toIsField K) (Spec.preimage a).hom
    have : Surjective a := ⟨fun x ↦ ⟨default, Subsingleton.elim (a default) x⟩⟩
    let comparison : pullback (pullback.snd f σ) b ≅ pullback (pullback.snd f y) a :=
      pullbackLeftPullbackSndIso f σ b ≪≫ pullback.congrHom rfl hab ≪≫
        (pullbackLeftPullbackSndIso f y a).symm
    have hAbove : P (pullback (pullback.snd f σ) b) := pullback_of_geometrically hCover K' b
    exact descend (pullback.fst (pullback.snd f y) a) (P.prop_of_iso comparison hAbove)

end AlgebraicGeometry
