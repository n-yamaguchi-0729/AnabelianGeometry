/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.Groupoids.CechGroupoidFlat
public import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.InvariantQuotientSchemes
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.BaseChange

/-!
# Affine descent along finite flat covers

The Čech groupoid of a finite faithfully flat morphism from an affine scheme has an affine
invariant quotient. Faithfully flat descent identifies that quotient with the target.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Stacks.Groupoids Stacks.Morphisms

namespace AlgebraicGeometry

universe u

/-- Affineness descends along a finite flat surjection locally of finite presentation. -/
theorem isAffine_of_finite_flat_surjective {X Y : Scheme.{u}} (p : X ⟶ Y)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [Surjective p] [IsAffine X] :
    IsAffine Y := by
  let f : Over.mk p ⟶ Over.mk (𝟙 Y) := Over.homMk p (Category.comp_id p)
  let G := cechGroupoid f
  have : IsAffine G.objects.left := ‹IsAffine X›
  have : IsFiniteLocallyFree f.left :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation p).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  have : IsFiniteLocallyFree G.source.left :=
    cechGroupoid_source_left (P := @IsFiniteLocallyFree) f inferInstance
  have : IsFiniteLocallyFree G.target.left :=
    cechGroupoid_target_left (P := @IsFiniteLocallyFree) f inferInstance
  have : IsFinite G.target.left :=
    ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation G.target.left).mp
      inferInstance).1
  have : IsAffine G.arrows.left := isAffine_of_isAffineHom G.target.left
  have hpair : IsKernelPair p G.target.left G.source.left := by
    change IsPullback (pullback.fst f f).left (pullback.snd f f).left f.left f.left
    exact overFibreProduct_isPullback f f
  let hquot := hpair.toCoequalizer (regularEpiOfEffectiveEpi p)
  let q : X ⟶ Spec (CommRingCat.of (invariantRing G)) :=
    GroupoidScheme.objectsToInvariantSpectrum G
  have hq : G.target.left ≫ q = G.source.left ≫ q :=
    GroupoidScheme.target_comp_objectsToInvariantSpectrum G
  let a : Y ⟶ Spec (CommRingCat.of (invariantRing G)) := hquot.desc (Cofork.ofπ q hq)
  have ha : p ≫ a = q := Cofork.IsColimit.π_desc hquot
  obtain ⟨b, hb, -⟩ :=
    GroupoidScheme.existsUnique_comp_objectsToInvariantSpectrum_scheme G p hpair.w
  let e : Y ≅ Spec (CommRingCat.of (invariantRing G)) :=
    { hom := a
      inv := b
      hom_inv_id := Cofork.IsColimit.hom_ext hquot (by
        change p ≫ (a ≫ b) = p ≫ 𝟙 Y
        erw [← Category.assoc, ha, hb, Category.comp_id])
      inv_hom_id := GroupoidScheme.ext_of_comp_objectsToInvariantSpectrum G _ _ (by
        change q ≫ (b ≫ a) = q ≫ 𝟙 _
        erw [← Category.assoc, hb, ha, Category.comp_id]) }
  exact @IsAffine.of_isIso _ _ e.hom e.isIso_hom inferInstance

/-- An open with affine preimage under a finite flat cover is affine. -/
theorem isAffineOpen_of_finite_flat_surjective_preimage {X Y : Scheme.{u}} (p : X ⟶ Y)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [Surjective p]
    (V : Y.Opens) (hV : IsAffineOpen (p ⁻¹ᵁ V)) : IsAffineOpen V := by
  have h := (isPullback_morphismRestrict p V).flip
  have : IsFinite (p ∣_ V) := MorphismProperty.of_isPullback (P := @IsFinite) h inferInstance
  have : Flat (p ∣_ V) := MorphismProperty.of_isPullback (P := @Flat) h inferInstance
  have : LocallyOfFinitePresentation (p ∣_ V) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) h inferInstance
  have : Surjective (p ∣_ V) := MorphismProperty.of_isPullback (P := @Surjective) h inferInstance
  have : IsAffine (p ⁻¹ᵁ V).toScheme := hV
  exact isAffine_of_finite_flat_surjective (p ∣_ V)

end AlgebraicGeometry
