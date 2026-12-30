/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.ProjectiveLineRatFuncCoordinate
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.AlgebraicCurves.Models.FunctionFields.FieldReparametrization
public import Nyll.SchemeTheory.ProjectiveSpace.ProjectiveLineSmooth

public import Nyll.AlgebraicCurves.Models.Construction.WithFieldIdentification

/-! # Projective coordinates for the rational function field -/

@[expose] public section

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_isPullback_map.AlgebraicGeometry.ProjSpace
namespace AlgebraicGeometry.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj
  projectiveLine_smoothOfRelativeDimension
variable (k : Type u) [Field k]

/-- The projective line as a model of the rational function field. -/
def projectiveLineRatFuncModel : CurveModel k (RatFunc k) :=
  CurveModel.withFieldIdentification (π k 1) (projectiveLineRatFuncEquiv k)
    (projectiveLineRatFuncEquiv_algebraMap k)

@[simp] theorem projectiveLineRatFuncModel_C :
    (projectiveLineRatFuncModel k).C =
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k) : Scheme) := rfl

@[simp] theorem projectiveLineRatFuncModel_toBase :
    (projectiveLineRatFuncModel k).toBase = π k 1 := rfl

@[simp] theorem projectiveLineRatFuncModel_ffEquiv :
    (projectiveLineRatFuncModel k).ffEquiv = projectiveLineRatFuncEquiv k := rfl

end AlgebraicGeometry.ProjSpace
