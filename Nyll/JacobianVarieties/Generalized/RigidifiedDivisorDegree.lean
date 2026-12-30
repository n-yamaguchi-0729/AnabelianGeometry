/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.RigidifiedEulerDegree
public import Nyll.JacobianVarieties.Generalized.DivisorRigidification
public import Nyll.AlgebraicCurves.Models.Points.IsRationalPointPlace
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Models.Divisors.CartierPointSums

/-! # The actual divisor-to-bundle map preserves degree -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.GeneralizedJacobian.RigidifiedLineBundle
open scoped BigOperators

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K : Type u} [Field K]
  {F : Type v} [Field F] [Algebra K F]
  (M : CurveModel K F) (I : M.C.IdealSheafData) (hI : I.IsInvertible)
  (𝒱 : M.C.TwoAffineOpenCover)

include M in
/-- Every actual place of this algebraically closed model has residue degree one. -/
theorem place_deg_eq_one [IsAlgClosed K] (w : Place K F) : w.deg = 1 := by
  have h := Place.deg_eq_one_of_isRational
    (M.isRational_pointEquivPlace (M.pointEquivPlace.symm w))
  simpa only [M.pointEquivPlace.apply_symm_apply] using h

variable [GeometricallyIntegral M.toBase]

/-- The Euler degree of a rigidified point ideal is its residue degree. -/
theorem eulerDegree_rigidifiedPointBundle_eq_degree (w : Place K F)
    (hw : M.cartierModulus I hI w = 0) :
    eulerDegree M.toBase 𝒱 I.subschemeι
      (Additive.ofMul (classOf (M.rigidifiedPointBundle I hI w hw))) = w.deg := by
  let x := M.placeEquiv.symm w
  let Q := Modulus.closedPointIdeal x.val x.property
  have hQ : Q.IsInvertible := Modulus.closedPointIdeal_isInvertible M.toBase x.val x.property
  obtain ⟨hfin, hr⟩ := M.closedPointIdeal_finite_and_finrank x
  have hdeg (t : Spec (.of K)) : (Q.subschemeι ≫ M.toBase).finrank t = w.deg := by
    have hx : M.placeOfPoint x = w := M.placeEquiv.apply_symm_apply w
    exact (hr t).trans (congrArg Place.deg hx)
  have hχ := hQ.eulerChar_sectionsOf_tensor_invModule_eq
    M.toBase hfin hdeg (𝟙_ M.C.Modules) (Scheme.Modules.IsInvertible.unit M.C) 𝒱
  change moduleEulerCharacteristic M.toBase 𝒱 (𝟙_ M.C.Modules ⊗ Q.invModule) =
    moduleEulerCharacteristic M.toBase 𝒱 (𝟙_ M.C.Modules) + (w.deg : ℤ) at hχ
  rw [moduleEulerCharacteristic_iso M.toBase 𝒱 (λ_ Q.invModule)] at hχ
  rw [eulerDegree_classOf]
  change moduleEulerCharacteristic M.toBase 𝒱 Q.invModule -
    moduleEulerCharacteristic M.toBase 𝒱 (𝟙_ M.C.Modules) = (w.deg : ℤ)
  omega

/-- A simple point over an algebraically closed field has Euler degree one. -/
theorem eulerDegree_rigidifiedPointBundle [IsAlgClosed K] (w : Place K F)
    (hw : M.cartierModulus I hI w = 0) :
    eulerDegree M.toBase 𝒱 I.subschemeι
      (Additive.ofMul (classOf (M.rigidifiedPointBundle I hI w hw))) = 1 := by
  rw [M.eulerDegree_rigidifiedPointBundle_eq_degree I hI 𝒱 w hw, M.place_deg_eq_one w]
  rfl

/-- The actual class of every divisor avoiding the full modulus has exactly
its usual function-field degree. -/
theorem eulerDegree_rigidifiedDivisorAwayHom
    (E : (M.cartierModulus I hI).divAway) :
    eulerDegree M.toBase 𝒱 I.subschemeι (M.rigidifiedDivisorAwayHom I hI E) =
      Divisor.degree (E : Divisor K F) := by
  classical
  change eulerDegree M.toBase 𝒱 I.subschemeι (M.rigidifiedDivisorHom I hI E.val) = _
  rw [rigidifiedDivisorHom, Finsupp.liftAddHom_apply, Divisor.degree,
    Finsupp.liftAddHom_apply]
  change eulerDegree M.toBase 𝒱 I.subschemeι
    (∑ w ∈ E.val.support, E.val w • Additive.ofMul (M.rigidifiedPointClass I hI w)) =
      ∑ w ∈ E.val.support, E.val w * (w.deg : ℤ)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have hwa : M.cartierModulus I hI w = 0 := by
    by_contra hmod
    exact (Finsupp.mem_support_iff.mp hw) (E.property w hmod)
  rw [map_zsmul, rigidifiedPointClass, dite_eq_left hwa,
    M.eulerDegree_rigidifiedPointBundle_eq_degree I hI 𝒱 w hwa, zsmul_eq_mul, Int.cast_id]

end AlgebraicCurve.CurveModel
