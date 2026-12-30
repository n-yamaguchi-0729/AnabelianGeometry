/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusOriginalBase
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusIso

/-! # Geometric genus on field fibres and their scalar extensions -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- An intermediate Cartesian model does not change the genus of a specified
field fibre. -/
theorem geometricGenus_over_intermediate_model
    {K : Type} [Field K] {B X B' X' : Scheme}
    {c : X ⟶ B} {c' : X' ⟶ B'} [GeometricallyIntegral c] [GeometricallyIntegral c']
    {u : B' ⟶ B} {i : X' ⟶ X} (h : IsPullback i c' c u)
    {g : Spec (.of K) ⟶ B'} {a : Spec (.of K) ⟶ B} (ha : g ≫ u = a) :
    geometricGenus K (pullback.snd c' g) = geometricGenus K (pullback.snd c a) := by
  have hh : IsPullback (pullback.fst c' g ≫ i) (pullback.snd c' g) c a :=
    ha ▸ (IsPullback.of_hasPullback c' g).paste_horiz h
  exact geometricGenus_eq_of_iso K _ _ hh.isoPullback hh.isoPullback_hom_snd

/-- Over any algebraically closed field extension, the actual geometric
base change has the same genus, in either pullback convention. -/
theorem geometricGenus_pullback_fst_of_isAlgClosed
    (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] [IsAlgClosed Ω]
    {D : Scheme} [IsIntegral D] (d : D ⟶ Spec (.of E))
    [IsProper d] [SmoothOfRelativeDimension 1 d] [GeometricallyIntegral d] :
    geometricGenus Ω (pullback.fst (Spec.algebraMap E Ω) d) = geometricGenus E d := by
  let s := Spec.algebraMap E Ω
  have : SmoothOfRelativeDimension 1 (pullback.snd d s) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback d s) inferInstance
  have : IsIntegral (pullback d s : Scheme) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd d s)
  let _ : Algebra Ω (pullback d s).functionField :=
    (baseToFunctionField (pullback.snd d s)).toAlgebra
  exact (geometricGenus_eq_of_iso Ω (pullback.fst s d) (pullback.snd d s)
    (pullbackSymmetry s d) (pullbackSymmetry_hom_comp_snd s d)).trans
    ((geometricGenus_eq_nativeFunctionField Ω (pullback.snd d s)).trans
      (geometricGenus_eq_genusFF_baseChange E d Ω).symm)

/-- The geometric genus of a proper smooth curve is unchanged over a
prescribed algebraically closed extension. -/
theorem geometricGenus_pullback_snd_of_isAlgClosed
    (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] [IsAlgClosed Ω]
    {D : Scheme} [IsIntegral D] (d : D ⟶ Spec (.of E))
    [IsProper d] [SmoothOfRelativeDimension 1 d] [GeometricallyIntegral d] :
    geometricGenus Ω (pullback.snd d (Spec.algebraMap E Ω)) = geometricGenus E d := by
  let b := Spec.algebraMap E Ω
  exact (geometricGenus_eq_of_iso Ω (pullback.fst b d) (pullback.snd d b)
    (pullbackSymmetry b d) (pullbackSymmetry_hom_comp_snd b d)).symm.trans
      (geometricGenus_pullback_fst_of_isAlgClosed E Ω d)

/-- A proper smooth field fibre has the same geometric genus after an
arbitrary extension of the coefficient field. -/
theorem geometricGenus_pullback_snd_field
    (E K : Type) [Field E] [Field K] [Algebra E K] {D : Scheme} [IsIntegral D]
    (d : D ⟶ Spec (.of E)) [IsProper d] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral d] :
    geometricGenus K (pullback.snd d (Spec.algebraMap E K)) = geometricGenus E d := by
  let Ω := AlgebraicClosure K
  let b := Spec.algebraMap E K
  let a := Spec.algebraMap K Ω
  have h : a ≫ b = Spec.algebraMap E Ω := by
    unfold a b
    simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  have : SmoothOfRelativeDimension 1 (pullback.snd d b) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback d b) inferInstance
  have : IsIntegral (pullback d b : Scheme) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd d b)
  have hp := geometricGenus_over_intermediate_model (IsPullback.of_hasPullback d b) h
  exact (geometricGenus_pullback_snd_of_isAlgClosed K Ω (pullback.snd d b)).symm.trans
    (hp.trans (geometricGenus_pullback_snd_of_isAlgClosed E Ω d))

/-- The same equality with a model already given over the starting base. -/
theorem geometricGenus_of_fieldFibre_tower
    {E K : Type} [Field E] [Field K] [Algebra E K] {S D : Scheme}
    (d : D ⟶ S) [IsProper d] [SmoothOfRelativeDimension 1 d] [GeometricallyIntegral d]
    (b : Spec (.of E) ⟶ S) {a : Spec (.of K) ⟶ S} (h : Spec.algebraMap E K ≫ b = a) :
    geometricGenus K (pullback.snd d a) = geometricGenus E (pullback.snd d b) := by
  have : SmoothOfRelativeDimension 1 (pullback.snd d b) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback d b) inferInstance
  have : IsIntegral (pullback d b : Scheme) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd d b)
  exact (geometricGenus_over_intermediate_model (IsPullback.of_hasPullback d b) h).symm.trans
    (geometricGenus_pullback_snd_field E K (pullback.snd d b))

end AnabelianGeometry.WeightFiltration
