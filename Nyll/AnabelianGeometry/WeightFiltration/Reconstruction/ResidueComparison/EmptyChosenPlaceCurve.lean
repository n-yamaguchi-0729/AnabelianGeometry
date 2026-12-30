/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.ConstantTwistTower
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.EmptyBoundaryOpenLift
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.ChosenDegreeOnePlaceModels
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitBoundaryFiniteEtale

/-! # Chosen place models when the boundary is empty -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- A Cartesian square remains Cartesian after replacing the target by
an isomorphic scheme and composing the source map with the inverse. -/
theorem isPullback_comp_inv_of_isIso
    {W A B C X : Scheme} {q : W ⟶ A} {a : W ⟶ C} {b : A ⟶ B} {c : C ⟶ B}
    (h : IsPullback q a b c) (j : X ⟶ C) [IsIso j] :
    IsPullback q (a ≫ inv j) b (j ≫ c) := by
  have hj : IsPullback c (inv j) (𝟙 B) (j ≫ c) :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, IsIso.inv_hom_id_assoc]⟩
  have ht := h.paste_vert hj
  rwa [Category.comp_id] at ht

/-- Package a compact integral curve and its actual generic fibre as a
chosen-place open model. The empty boundary retains the original label type. -/
@[expose] def emptyChosenPlaceOpenCurve
    {k L A : Type} [Field k] [Field L] [CommRing A] [Algebra k L] [Algebra A L]
    {C X Y W : Scheme} (c : C ⟶ Spec (.of k)) (j : X ⟶ C) [IsIso j]
    (f : Y ⟶ Spec (.of A)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f] (M : Type) [IsEmpty M]
    {q : W ⟶ Spec (.of L)} {u : W ⟶ C} {v : W ⟶ Y}
    (hu : IsPullback q u (Spec.algebraMap k L) c)
    (hv : IsPullback q v (Spec.algebraMap A L) f) :
    ChosenPlaceOpenCurve (F := L) (A := A) (j ≫ c) M := by
  let m : M → (Spec (.of A) ⟶ Y) := fun i => isEmptyElim i
  have hm (i : M) : m i ≫ f = 𝟙 _ := isEmptyElim i
  have hi (z : Spec (.of A)) : Function.Injective (fun i => m i z) :=
    fun _ _ _ => Subsingleton.elim _ _
  let h := exists_splitBoundaryIdealSheaf f m hm hi
  let I := h.choose
  have : IsIso I.supportComplement.ι :=
    isIso_supportComplement_of_empty_sections I m h.choose_spec.2
  exact
    { total := Y
      base := f
      proper := inferInstance
      smooth := inferInstance
      connected := inferInstance
      boundary := I
      boundaryEtale := h.choose_spec.1
      marks := m
      sectionOf := hm
      distinct := hi
      support := h.choose_spec.2
      generic := W
      genericBase := q
      toOriginal := u ≫ inv j
      originalCartesian := isPullback_comp_inv_of_isIso hu j
      toIntegral := v ≫ inv I.supportComplement.ι
      integralCartesian := isPullback_comp_inv_of_isIso hv I.supportComplement.ι }

/-- Construct the same package directly from the original compactification
and the two Cartesian squares over an intermediate coefficient model. -/
@[expose] def emptyChosenPlaceOpenCurveOfModel
    {k E L T A : Type} [Field k] [Field E] [Field L] [CommRing T] [CommRing A]
    [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L] [Algebra T E] [Algebra A L]
    (η : T →+* A) (hη : (algebraMap A L).comp η = (algebraMap E L).comp (algebraMap T E))
    {C X Y Z : Scheme} (c : C ⟶ Spec (.of k)) (j : X ⟶ C) [IsIso j]
    (f : Y ⟶ Spec (.of T)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f] (g : Z ⟶ Spec (.of A)) (M : Type) [IsEmpty M]
    {u : pullback c (Spec.algebraMap k E) ⟶ Y} {v : Z ⟶ Y}
    (hu : IsPullback u (pullback.snd c (Spec.algebraMap k E)) f (Spec.algebraMap T E))
    (hv : IsPullback v g f (Spec.map (CommRingCat.ofHom η))) :
    ChosenPlaceOpenCurve (F := L) (A := A) (j ≫ c) M := by
  have : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) hv inferInstance
  have : SmoothOfRelativeDimension 1 g :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback hv inferInstance
  have : GeometricallyConnected g :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) hv inferInstance
  let b := Spec.algebraMap k E
  let a := Spec.algebraMap E L
  let r := Spec.algebraMap A L
  let t := Spec.map (CommRingCat.ofHom η)
  let cE := pullback.snd c b
  let p := pullback.fst cE a
  let q := pullback.snd cE a
  have h₁ : a ≫ b = Spec.algebraMap k L := Scheme.spec_algebraMap_tower k E L
  have h₂ : a ≫ Spec.algebraMap T E = r ≫ t := by
    unfold a r t
    simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hη]
  have hC : IsPullback (p ≫ pullback.fst c b) q c (Spec.algebraMap k L) :=
    h₁ ▸ (IsPullback.of_hasPullback cE a).paste_horiz (IsPullback.of_hasPullback c b)
  have hY : IsPullback (p ≫ u) q f (r ≫ t) :=
    h₂ ▸ (IsPullback.of_hasPullback cE a).paste_horiz hu
  exact emptyChosenPlaceOpenCurve c j g M hC.flip (hY.of_right' hv).flip

end AnabelianGeometry.WeightFiltration
