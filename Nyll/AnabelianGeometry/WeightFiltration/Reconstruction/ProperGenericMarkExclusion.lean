/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperGenericMarkedTarget
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedIsomorphismAtSections

/-! # Generic obstruction for a variable point on the target model -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- On the whole model, the generic point of the target field fibre cannot
be the image of the fixed source section under an isomorphism of the
geometric generic fibres. -/
theorem not_markedIsomorphismAt_generic_model
    {E K : Type} [Field E] [Field K] [CharZero K] [Algebra E K] [Algebra.Transcendental E K]
    {B C D : Scheme} (c : C ⟶ B) (d : D ⟶ B)
    [IsProper d] [SmoothOfRelativeDimension 1 d] [GeometricallyIntegral d]
    (m : B ⟶ C) (hm : m ≫ c = 𝟙 B) (b : Spec (.of E) ⟶ B)
    (hg : 2 ≤ geometricGenus E (pullback.snd d b))
    (y : Spec (.of K) ⟶ pullback d b) [Mono y]
    (hy : y ≫ pullback.snd d b = Spec.algebraMap E K) :
    let a := Spec.algebraMap K (AlgebraicClosure K) ≫ y ≫ pullback.fst d b
    ¬ MarkedIsomorphismAt c d (a ≫ d) ((a ≫ d) ≫ m) a := by
  intro a h
  let Ω := AlgebraicClosure K
  let t := Spec.algebraMap K Ω
  let s := Spec.algebraMap E Ω
  let x := baseChangeBoundarySection c b m hm
  have h₁ : x ≫ pullback.snd c b = 𝟙 _ := baseChangeBoundarySection_snd c b m hm
  have h₂ : x ≫ pullback.fst c b = b ≫ m := baseChangeBoundarySection_fst c b m hm
  have hx : (s ≫ x) ≫ pullback.snd c b = s := by rw [Category.assoc, h₁, Category.comp_id]
  have hz : (t ≫ y) ≫ pullback.snd d b = s := by
    rw [Category.assoc, hy]
    unfold t s
    simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  have ha : a ≫ d = s ≫ b := by
    change (t ≫ y ≫ pullback.fst d b) ≫ d = _
    rw [← Category.assoc t y, Category.assoc, pullback.condition, ← Category.assoc, hz]
  have : SmoothOfRelativeDimension 1 (pullback.snd d b) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback d b) inferInstance
  have : IsIntegral (pullback d b : Scheme) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd d b)
  apply not_markedIsomorphismAt_generic_target E K (pullback.snd c b)
    (pullback.snd d b) hg x h₁ y
  apply (MarkedIsomorphismAt.baseChange_iff (IsPullback.of_hasPullback c b).flip
    (IsPullback.of_hasPullback d b).flip hx hz).mpr
  rw [Category.assoc s x, h₂, ← Category.assoc s b, ← ha, Category.assoc t y]
  exact h

end AnabelianGeometry.WeightFiltration
