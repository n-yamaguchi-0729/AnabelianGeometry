/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.GeometricOpenCurveModel
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import Nyll.EtaleFundamentalGroups.Purity.ConnectedCoverGenericNormalizationFinite

/-! # Curve models on the original geometric fibres of a relative marked curve -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory Limits
open AlgebraicCurves.Models.Proofs.IsCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one

namespace EtaleFundamentalGroups

universe u

/-- A literal fibre of a proper smooth relative curve supplies its actual
curve model, with the induced dense open, function field, and base equations. -/
theorem exists_relativeGeometricFibreOpenCurveModel
    {B : Scheme.{u}} {C U : Scheme.{u}} (f : C ⟶ B)
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j]
    {K : Type u} [Field K] [PerfectField K] (s : Spec (.of K) ⟶ B)
    [Nonempty (pullback s (j ≫ f) : Scheme)] :
    let C' := pullback f s
    let c' := pullback.snd f s
    let X' := pullback s (j ≫ f)
    let : IsIntegral C' := GeometricallyIntegral.isIntegral_of_subsingleton c'
    let : Algebra K C'.functionField := (baseToFunctionField c').toAlgebra
    Algebra.EssFiniteType K C'.functionField ∧ IsCurveOver K C'.functionField ∧
      ∃ (M : CurveModel K C'.functionField) (a : M.C ≅ C') (i : X' ⟶ M.C)
        (_ : IsIntegral X'), IsNormalIntegral X' ∧ CompactSpace X' ∧ IsOpenImmersion i ∧
          DenseRange i ∧ a.hom ≫ c' = M.toBase ∧
          i ≫ a.hom ≫ pullback.fst f s = pullback.snd s (j ≫ f) ≫ j ∧
          i ≫ M.toBase = pullback.fst s (j ≫ f) := by
  intro C' c' X' intC' alg
  let M : CurveModel K C'.functionField := CurveModel.ofSmoothProperCurve c'
  let a : M.C ≅ C' := Iso.refl C'
  let l := coefficientModelMap s f j
  let i : X' ⟶ M.C := l ≫ (pullbackSymmetry s f).hom
  let : IsOpenImmersion l := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback s f j).flip inferInstance
  let : IsOpenImmersion (pullbackSymmetry s f).hom := inferInstance
  let : IsOpenImmersion i := IsOpenImmersion.comp l (pullbackSymmetry s f).hom
  let : Smooth c' := SmoothOfRelativeDimension.smooth 1 c'
  have hNormal : IsNormalIntegral C' := IsNormalIntegral.of_stalks C'
    (fun x ↦ (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field c' x).2)
  let : IsNormalIntegral M.C := hNormal
  let : IsIntegral X' := isIntegral_of_isOpenImmersion i
  let : IsNormalIntegral X' := IsNormalIntegral.of_isOpenImmersion i
  let : CompactSpace X' :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst s (j ≫ f))
  have hft : Algebra.EssFiniteType K C'.functionField :=
    (SmoothModelFunctionField.stageA c').1
  have hC : IsCurveOver K C'.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one c'
      (RingEquiv.refl _) (fun _ ↦ rfl)
  have hi : DenseRange i := i.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace i
  have hp : i ≫ a.hom ≫ pullback.fst f s = pullback.snd s (j ≫ f) ≫ j := by
    change (l ≫ (pullbackSymmetry s f).hom) ≫ pullback.fst f s =
      pullback.snd s (j ≫ f) ≫ j
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  have hb : i ≫ M.toBase = pullback.fst s (j ≫ f) := by
    change (l ≫ (pullbackSymmetry s f).hom) ≫ pullback.snd f s = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst _ _ _
  exact ⟨hft, hC, M, a, i, inferInstance, inferInstance, inferInstance, inferInstance,
    hi, Category.id_comp c', hp, hb⟩

end EtaleFundamentalGroups
