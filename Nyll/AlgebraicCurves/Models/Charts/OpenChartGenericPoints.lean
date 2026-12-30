/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.SchemeTheory.FunctionFields.OpenChartGenericPoints
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-! # Generic chart points of curve models over the ground field -/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace AlgebraicCurve
universe u

namespace CurveModel

/-- The canonical model coordinate gives a generic point over the ground field. -/
theorem functionFieldChartPoint_comp_toBase
    {K F : Type u} [Field K] [Field F] [Algebra K F] (M : CurveModel K F) :
    M.C.functionFieldChartPoint M.ffEquiv ≫ M.toBase =
      Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
  have hcoeff : M.ffEquiv.symm.toRingHom.comp (baseToFunctionField M.toBase) =
      algebraMap K F := by
    ext a
    change M.ffEquiv.symm (baseToFunctionField M.toBase a) = _
    rw [← M.ffEquiv_algebraMap, M.ffEquiv.symm_apply_apply]
  unfold Scheme.functionFieldChartPoint
  rw [Category.assoc, fromSpecStalk_genericPoint_comp_base,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcoeff]

/-- The generic point of the actual arithmetic open satisfies the exact
arithmetic base-point equation after extension to the ambient field. -/
theorem functionFieldChartPoint_open_ambient_comp_toBase
    {K F Ω : Type u} [Field K] [Field F] [Field Ω]
    [Algebra K F] [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω]
    (M : CurveModel K F) {X : Scheme.{u}} [IsIntegral X]
    (i : X ⟶ M.C) [IsOpenImmersion i] :
    (Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫
        X.functionFieldChartPoint (M.ffEquiv.trans i.functionFieldRingEquivOfIsOpenImmersion)) ≫
      (i ≫ M.toBase) = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
  rw [Category.assoc, ← Category.assoc
      (X.functionFieldChartPoint (M.ffEquiv.trans i.functionFieldRingEquivOfIsOpenImmersion))
      i M.toBase,
    Scheme.functionFieldChartPoint_comp_openImmersion,
    functionFieldChartPoint_comp_toBase,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq K F Ω]

end CurveModel
end AlgebraicCurve
