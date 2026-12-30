/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.Descent.IsSeparatedFgSubalgebra

import Mathlib.Data.Finset.Order
import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Smooth

/-! # Smooth descent over a finite affine cover

The Stacks result needs quasi-separated objects. Apply it separately on
affine opens, then transport smoothness to one upper bound of the stages.
This also works when the given source is not quasi-separated.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

private theorem smooth_chart {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of R))
    [LocallyOfFinitePresentation f]
    (h : Smooth (pullback.snd f (SubalgebraStages.specHomTop (A := A)))) :
    ∃ T : FGSubalgebra R A,
      Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R T.val)))) := by
  have : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let U := Over.mk f
  let V := Over.mk (𝟙 (Spec (.of R)))
  let m : U ⟶ V := Over.homMk f
  have : CompactSpace U.left := inferInstanceAs (CompactSpace X)
  have : QuasiSeparatedSpace U.left := inferInstanceAs (QuasiSeparatedSpace X)
  have : CompactSpace V.left := inferInstanceAs (CompactSpace (Spec (.of R)))
  have : QuasiSeparatedSpace V.left := inferInstanceAs (QuasiSeparatedSpace (Spec (.of R)))
  obtain ⟨T, fg, _, stage⟩ := FGSubalgebra.descend_property (R := R) (A := A)
    @Smooth @LocallyOfFinitePresentation m (inferInstanceAs (LocallyOfFinitePresentation f))
    ((overTerminal_property_iff @Smooth (SubalgebraStages.specHomTop (A := A)) U).mpr h) ∅
    (fun i Y Z n cy sy cz sz fp sm =>
      exists_smooth_baseChange_of_smooth_limitBaseChange (FGSubalgebra.specDiagram R A)
        (FGSubalgebra.specCone R A) i Y Z n (FGSubalgebra.nonempty_isLimit_specCone R A).some)
  exact ⟨⟨T, fg⟩, (overTerminal_property_iff @Smooth
    (Spec.map (CommRingCat.ofHom (algebraMap R T))) U).mp stage⟩

public theorem AlgebraicGeometry.Smooth.exists_fg_subalgebra_of_smooth_pullback_snd
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀)) [QuasiCompact f]
      [LocallyOfFinitePresentation f]
    [Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))) := by
  classical
  have : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := X.affineCover.finiteSubcover
  let g := SubalgebraStages.specHomTop (A₀ := A₀) (A := A)
  have charts (i : 𝒰.I₀) := smooth_chart (A := A) (𝒰.f i ≫ f) (by
    refine (MorphismProperty.cancel_left_of_respectsIso @Smooth
      (pullbackRightPullbackFstIso f g (𝒰.f i)).hom _).mp ?_
    rw [pullbackRightPullbackFstIso_hom_snd]
    infer_instance)
  choose T hT using charts
  let seed : FGSubalgebra A₀ A := ⟨Algebra.adjoin A₀ (s : Set A), Subalgebra.fg_adjoin_finset s⟩
  obtain ⟨B, hb⟩ := Finset.exists_le (insert seed (Finset.univ.image T))
  have sub : Algebra.adjoin A₀ (s : Set A) ≤ B.val := hb seed (Finset.mem_insert_self ..)
  refine ⟨B.val, B.property, Set.Subset.trans Algebra.subset_adjoin sub, ?_⟩
  let b := Spec.map (CommRingCat.ofHom (algebraMap A₀ B.val))
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{u}) (Q := RingHom.Smooth)
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth) (Scheme.Pullback.openCoverOfLeft 𝒰 f b)
  change ∀ i : 𝒰.I₀, Smooth ((Scheme.Pullback.openCoverOfLeft 𝒰 f b).f i ≫ pullback.snd f b)
  intro i
  have le : T i ≤ B :=
    hb _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem T (Finset.mem_univ i)))
  erw [Scheme.Pullback.openCoverOfLeft_f]
  erw [pullback.map, pullback.lift_snd, Category.comp_id]
  exact MorphismProperty.of_isPullback (P := @Smooth)
    (SubalgebraStages.isPullback_trans (FGSubalgebra.stages A₀ A) (𝒰.f i ≫ f) le) (hT i)

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Smooth_exists_fg_subalgebra_of_smooth_pullback_snd.SmoothDescGC7

public theorem smooth_pullback_snd_Spec_iff {A₀ B R : Type u}
    [CommRing A₀] [CommRing B] [CommRing R]
    [Algebra A₀ B] [Algebra A₀ R] :
    Smooth (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A₀ B)))
      (Spec.map (CommRingCat.ofHom (algebraMap A₀ R)))) ↔ Algebra.Smooth R (R ⊗[A₀] B) := by
  have : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let e := (pullbackSpecIso A₀ R B).symm ≪≫ pullbackSymmetry _ _
  rw [← MorphismProperty.cancel_left_of_respectsIso @Smooth e.hom]
  dsimp only [e, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst',
    HasRingHomProperty.Spec_iff (P := @Smooth) (Q := RingHom.Smooth),
    CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]

public theorem smooth_tensor_of_le {A₀ A B : Type u} [CommRing A₀] [CommRing A] [CommRing B]
    [Algebra A₀ A] [Algebra A₀ B] (T' T : Subalgebra A₀ A) (h : T' ≤ T)
    [Algebra.Smooth T' (T' ⊗[A₀] B)] : Algebra.Smooth T (T ⊗[A₀] B) := by
  apply smooth_pullback_snd_Spec_iff.mp
  exact MorphismProperty.of_isPullback (P := @Smooth)
    (SubalgebraStages.isPullback_trans (OrderHom.id : Subalgebra A₀ A →o Subalgebra A₀ A)
      (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))) h)
    ((smooth_pullback_snd_Spec_iff (R := T') (B := B) (A₀ := A₀)).mpr inferInstance)

variable {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]

public theorem exists_fg_subalgebra_smooth_tensorProduct
    {B₀ : Type u} [CommRing B₀] [Algebra A₀ B₀]
    [Algebra.FinitePresentation A₀ B₀] [Algebra.Smooth A (A ⊗[A₀] B₀)] (s : Finset A) :
    ∃ T : Subalgebra A₀ A, T.FG ∧ (↑s : Set A) ⊆ T ∧ Algebra.Smooth T (T ⊗[A₀] B₀) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀))
  have : LocallyOfFinitePresentation f :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have : Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A)))) :=
    (smooth_pullback_snd_Spec_iff (R := A) (B := B₀) (A₀ := A₀)).mpr inferInstance
  obtain ⟨T, fg, sub, sm⟩ := Smooth.exists_fg_subalgebra_of_smooth_pullback_snd f s
  exact ⟨T, fg, sub, (smooth_pullback_snd_Spec_iff (R := T) (B := B₀) (A₀ := A₀)).mp sm⟩

end Smooth_exists_fg_subalgebra_of_smooth_pullback_snd.SmoothDescGC7
end AlgebraicCurves.Geometry.Schemes.Proofs
