/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.SchemeTheory.FunctionFields.ScalarFunctoriality

/-! # Function field isomorphisms from algebra equivalences -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve

theorem _root_.AlgebraicCurve.nonempty_algEquiv_functionField_of_iso
    {K : Type u} [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (cX : X ⟶ Spec (CommRingCat.of K)) (cY : Y ⟶ Spec (CommRingCat.of K))
    (e : X ≅ Y) (he : e.hom ≫ cY = cX) :
    let := (baseToFunctionField cX).toAlgebra
    let := (baseToFunctionField cY).toAlgebra
    Nonempty (X.functionField ≃ₐ[K] Y.functionField) := by
  intro _ _
  have over : e.inv ≫ cX = cY := (Iso.inv_comp_eq e).mpr he.symm
  refine ⟨AlgEquiv.ofCommutes (e := e.inv.functionFieldRingEquivOfIsOpenImmersion) ?_⟩
  intro a
  exact (Scheme.Hom.functionFieldMap_baseToFunctionField cX e.inv
    e.inv.denseRange_of_isOpenImmersion a).trans
    (congrArg (fun d => baseToFunctionField d a) over)
