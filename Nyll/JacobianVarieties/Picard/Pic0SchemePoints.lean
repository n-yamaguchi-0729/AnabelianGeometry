/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.PointedPicard
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.SectionCoordinates
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.AbelJacobiPicardRepresentability
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Existence
public import Nyll.JacobianVarieties.Picard.Torsion.TorsionAlgebraicPoints
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralAlgClosed

/-! # A single proper scheme for the Abel map and the group operations of Pic⁰ -/

public section

open AlgebraicGeometry AlgebraicCurve CategoryTheory CategoryTheory.Limits NeronModelInfra
open AlgebraicGeometry.RelPicard GoodReductionJacobian

namespace JacobianVarieties.Picard

universe u v

/-- Over an algebraically closed field, the pointed place divisor gives the class
of the difference of the corresponding two rational points. -/
theorem placeDifference_eq_mk
    {K : Type u} {F : Type v} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] (p x : Place K F)
    (D : Divisor.degZero (K := K) (F := F))
    (hD : (D : Divisor K F) = Finsupp.single x 1 - Finsupp.single p 1) :
    Pic0.placeDifference p (IsCurveOver.deg_eq_one_of_isAlgClosed p) x = Pic0.mk D := by
  rw [Pic0.placeDifference, Pic0.pointedClass_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  change Finsupp.single x 1 - Finsupp.single p (Divisor.degree (Finsupp.single x 1)) =
    (D : Divisor K F)
  rw [hD, Divisor.degree_single, one_mul, IsCurveOver.deg_eq_one_of_isAlgClosed x, Nat.cast_one]

/-- The compact Jacobian of the given curve model realizes the pointed place
map and all group operations on one and the same proper separated scheme.
The section equivalence uses the literal identity of the base spectrum. -/
theorem exists_pic0_schemePoints
    {K : Type u} {F : Type v} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] (M : CurveModel K F) (p : Place K F) :
    ∃ (J : Scheme.{u}) (j : J ⟶ Spec (.of K)),
      IsProper j ∧ IsSeparated j ∧ Smooth j ∧ GeometricallyConnected j ∧
    ∃ (e : Pic0 K F ≃ SchemeHomOver (𝟙 (Spec (.of K))) j)
      (aj : M.C ⟶ J) (add : pullback j j ⟶ J) (neg : J ⟶ J),
      aj ≫ j = M.toBase ∧ add ≫ j = pullback.fst j j ≫ j ∧ neg ≫ j = j ∧
      (∀ x : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase,
        (e (Pic0.placeDifference p (IsCurveOver.deg_eq_one_of_isAlgClosed p)
          (M.pointEquivPlace x))).val = x.val ≫ aj) ∧
      (∀ u v : Pic0 K F, (e (u + v)).val =
        pullback.lift (e u).val (e v).val ((e u).property.trans (e v).property.symm) ≫ add) ∧
      (∀ u : Pic0 K F, (e (-u)).val = (e u).val ≫ neg) ∧
      ∀ a : Pic0 K F, ∃ τ : J ≅ J, τ.hom ≫ j = j ∧
        ∀ u : Pic0 K F, (e (u + a)).val = (e u).val ≫ τ.hom := by
  have : GeometricallyIntegral M.toBase := geometricallyIntegral_of_isAlgClosed M.toBase
  let ε := M.pointEquivPlace.symm p
  obtain ⟨D, ⟨hD⟩, hsD, hpD, hgD⟩ := exists_representsRelSubPic_of_field K M.toBase ε
  have : Smooth D.toBase := hsD
  have : IsProper D.toBase := hpD
  have : GeometricallyConnected D.toBase := hgD
  let G := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase ε) hD
  let hc : G.IsCommutative := RepresentsRelSubPic.relativeGroupLaw_isCommutative
    (P := algEquivZeroGroupCut M.toBase ε) hD
  obtain ⟨aj, _, hclass⟩ := exists_abelJacobi_of_representsRelSubPic K M.toBase ε D hD
  obtain ⟨a, ha, _⟩ := exists_pic0_addEquiv_algPoints_of_abelJacobi M ε D hD aj hclass
  obtain ⟨e, add, neg, he, haBase, hnBase, hAdd, hNeg, hTranslate⟩ :=
    G.exists_sectionCoordinates hc a
  refine ⟨_, D.toBase, hpD, inferInstance, hsD, hgD, e, aj.val, add, neg, aj.property,
    haBase, hnBase, ?_, hAdd, hNeg, hTranslate⟩
  intro x
  obtain ⟨Dₓ, hDₓ, hx⟩ := ha x
  have hε : M.pointEquivPlace ε = p := M.pointEquivPlace.apply_symm_apply p
  rw [hε] at hDₓ
  rw [placeDifference_eq_mk p (M.pointEquivPlace x) Dₓ hDₓ, he]
  exact hx

end JacobianVarieties.Picard
