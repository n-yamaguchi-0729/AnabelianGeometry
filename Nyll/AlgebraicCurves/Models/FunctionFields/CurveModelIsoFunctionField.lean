/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Points.IsoCompToBaseEqPlaceOfPointCongrEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.FunctionFields.OpenImmersionFunctionFieldIso
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.IsoCompEqOpenImmersion
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality

import Nyll.AlgebraicCurves.Models.FunctionFields.GermToFunctionFieldAppEq

/-! # Realizing field equivalences on proper curves -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace AlgebraicGeometry.Scheme

universe u

theorem exists_iso_functionFieldMap_eq
    {K : Type u} [Field K] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y]
    (cX : X ⟶ Spec (.of K)) (cY : Y ⟶ Spec (.of K))
    [IsProper cX] [SmoothOfRelativeDimension 1 cX]
    [IsProper cY] [Smooth cY]
    (ψ : X.functionField ≅ Y.functionField)
    (hψ : Spec.map ψ.inv ≫ Y.fromSpecStalk (genericPoint Y) ≫ cY =
      X.fromSpecStalk (genericPoint X) ≫ cX) :
    ∃ e : X ≅ Y, e.hom ≫ cY = cX ∧
      (X.fromSpecStalk (genericPoint X) ≫ e.hom =
        Spec.map ψ.inv ≫ Y.fromSpecStalk (genericPoint Y)) ∧
      ∀ hdense : DenseRange e.hom,
        CommRingCat.ofHom (e.hom.denseFieldMap hdense) = ψ.inv := by
  obtain ⟨V, hv, j, hj, base, square⟩ :=
    exists_isOpenImmersion_of_functionField_iso cX cY ψ hψ
  obtain ⟨i, over, extend⟩ :=
    exists_iso_comp_eq_of_isOpenImmersion_of_isProper cX cY V ⟨_, hv⟩ j base
  have gen : X.fromSpecStalk (genericPoint X) ≫ i.hom =
      Spec.map ψ.inv ≫ Y.fromSpecStalk (genericPoint Y) :=
    (congrArg (· ≫ i.hom) (V.fromSpecStalkOfMem_ι (genericPoint X) hv).symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (V.fromSpecStalkOfMem (genericPoint X) hv ≫ ·) extend).trans square))
  obtain ⟨_, pull⟩ := canonicalOfSquare i.hom ψ.inv.hom gen
  refine ⟨i, over, gen, fun _ => ?_⟩
  exact CommRingCat.hom_ext pull

end AlgebraicGeometry.Scheme

namespace AlgebraicCurve.CurveModel

universe u v w

theorem exists_iso_comp_toBase_eq_functionFieldMap_eq
    {K : Type u} [Field K]
    {F : Type v} [Field F] [Algebra K F] {F' : Type w} [Field F'] [Algebra K F']
    (φ : F ≃ₐ[K] F') (M : CurveModel K F) (M' : CurveModel K F') :
    ∃ e : M.C ≅ M'.C, e.hom ≫ M'.toBase = M.toBase ∧
      ∀ (hdense : DenseRange e.hom) (z : F'),
        e.hom.denseFieldMap hdense (M'.ffEquiv z) = M.ffEquiv (φ.symm z) := by
  obtain ⟨i, base, square, _⟩ := isoOfFieldEquiv M' M φ.symm
    (RingHom.isIntegral_of_surjective _ φ.symm.surjective)
  obtain ⟨_, pull⟩ := canonicalOfSquare i.hom
    (M.ffEquiv.toRingHom.comp (φ.symm.toAlgHom.toRingHom.comp M'.ffEquiv.symm.toRingHom)) square
  refine ⟨i, base, fun _ z => ?_⟩
  rw [pull]
  change M.ffEquiv (φ.symm (M'.ffEquiv.symm (M'.ffEquiv z))) = _
  rw [RingEquiv.symm_apply_apply]

end AlgebraicCurve.CurveModel
