/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Representability.CurveModelPicardRepresentabilityAbelJacobi
public import Nyll.JacobianVarieties.Pic0.NsmulEqJacobianPack
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.MultiplicationMorphisms
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral

/-!
# Divisibility of the actual degree-zero divisor class group

The curve supplies its Picard scheme and its actual group law. The proved
geometric surjectivity of multiplication then supplies divisibility of
Pic⁰; neither a Jacobian presentation nor divisibility is an input.
-/

@[expose] public section

universe u v

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard
open NeronModelInfra GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw
open AlgebraicCurves.Models.Proofs
open IsCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one

namespace AlgebraicCurve.CurveModel

/-- Multiplication by an integer invertible in the algebraically closed
constant field is surjective on the actual degree-zero divisor class group. -/
theorem pic0_exists_nsmul_eq
    {K : Type u} {F : Type v} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F)
    (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (n : ℕ) (_hn : n ≠ 0) (hchar : (n : K) ≠ 0) (x : Pic0 K F) :
    ∃ y : Pic0 K F, n • y = x := by
  exact Pic0.divideOnModel M ε n (isUnit_iff_ne_zero.mpr hchar) x

end AlgebraicCurve.CurveModel
