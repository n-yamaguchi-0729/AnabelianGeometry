/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTangentIndependent
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAbelDifferential

/-! # The cyclic Abel matrix and the common tangent kernel -/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.RelPicard CategoryTheory
open NeronModelInfra GoodReductionJacobian JacobianVarieties.Picard

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  (M : CurveModel K F)
  (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase) (D : RelativePic0Designation K M.toBase)
  (hD : RepresentsRelSubPic M.toBase ε (algEquivZeroCut M.toBase ε) D)
  (hc : (hD.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase ε)).IsCommutative)
  (aj : SchemeHomOver M.toBase D.toBase)

local notation "G" => hD.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase ε)

/-- The linear criterion used for the cyclic Abel matrix agrees with
injectivity of the differential on dual-number points. -/
theorem abelTangentIndependent_coefficients_iff (haj : AbelDualClass hD aj)
    {W : Divisor K F} (hw : IsCanonicalClass W)
    {n : ℕ} (m : ℕ) (P : Columns (genusFF K F) n → Place K F) :
    AbelTangentIndependent G hc aj (coefficients (genusFF K F) n m)
      (fun i => M.pointEquivPlace.symm (P i)) ↔ AbelIndependent m W P :=
  abelTangentIndependent_iff M ε D hD hc aj haj hw _ _

end AlgebraicCurve.Divisor.ThetaCycle
