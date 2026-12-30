/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Ramification.FiniteCurveBoundaryMap
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverDegree

/-! # The literal function-field map of an actual compactified open square -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral

/-- Generic compatibility of both chosen models identifies the finite
proper field map with the original open-cover field map. -/
theorem finiteCurveFieldMap_eq_of_literal_open_square
    {κ : Type} [Field κ] [IsAlgClosed κ]
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [Algebra κ X.functionField] [Algebra κ Y.functionField]
    (M : CurveModel κ X.functionField) (N : CurveModel κ Y.functionField)
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hsurj : Function.Surjective d)
    (j : X ⟶ M.C) (k : Y ⟶ N.C) (f : Y ⟶ X)
    (hj : DenseRange j) (hk : DenseRange k) (hf : DenseRange f)
    (hsquare : k ≫ d = f ≫ j)
    (hbase : algebraMap X.functionField X.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    (hcover : algebraMap Y.functionField Y.functionField =
      (k.denseFieldMap hk).comp N.ffEquiv.toRingHom) :
    (M.finiteCurveFieldMap N d hd hsurj).toRingHom = f.denseFieldMap hf := by
  let φ := M.finiteCurveFieldMap N d hd hsurj
  let hD : DenseRange d := hsurj.denseRange
  have hcomp :
      (k.denseFieldMap hk).comp (d.denseFieldMap hD) =
        (f.denseFieldMap hf).comp (j.denseFieldMap hj) := by
    have hleft := functionFieldMap_comp_of_dense d hD k hk
    have hright := functionFieldMap_comp_of_dense j hj f hf
    exact hleft.trans ((Scheme.Hom.functionFieldMap_congr (k ≫ d) (f ≫ j)
      hsquare _ _).trans hright.symm)
  ext a
  change φ a = f.denseFieldMap hf a
  calc
    φ a = k.denseFieldMap hk (N.ffEquiv (φ a)) :=
      DFunLike.congr_fun hcover (φ a)
    _ = k.denseFieldMap hk (d.denseFieldMap hD (M.ffEquiv a)) :=
      congrArg (k.denseFieldMap hk)
        (finiteCurveFieldMap_eq_actual_functionFieldMap M N d hd hsurj a)
    _ = f.denseFieldMap hf (j.denseFieldMap hj (M.ffEquiv a)) :=
      DFunLike.congr_fun hcomp (M.ffEquiv a)
    _ = f.denseFieldMap hf a :=
      congrArg (f.denseFieldMap hf) (DFunLike.congr_fun hbase a).symm

end EtaleFundamentalGroups
