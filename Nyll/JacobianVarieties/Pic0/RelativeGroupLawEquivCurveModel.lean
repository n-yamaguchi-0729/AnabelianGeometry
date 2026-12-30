/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.JacobianVarieties.Picard.Representability.CurveModelPicardRepresentabilityAbelJacobi

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup

/-! # The pointed curve model and its commutative Jacobian law -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open AlgebraicCurve

namespace AlgebraicCurve.Pic0

theorem exists_relativeGroupLaw_equiv_of_curveModel
    (K : Type u) [Field K] [IsAlgClosed K] (F : Type v) [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F)
    (s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _}) :
    ∃ (J : Scheme.{u}) (f : J ⟶ Spec (CommRingCat.of K)) (L : RelativeGroupLaw K f)
      (aj : SchemeHomOver M.toBase f)
      (pts : Pic0 K F ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f),
      AbelianSchemePropertyBundle K f ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
        L.mul t x y = L.mul t y x) ∧
      s.val ≫ aj.val = (L.one (𝟙 (Spec (CommRingCat.of K)))).val ∧
      (∀ x y : Pic0 K F, pts (x + y) = L.mul (𝟙 (Spec (CommRingCat.of K))) (pts x) (pts y)) ∧
      ∀ x : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _},
        ∃ Dv : Divisor.degZero (K := K) (F := F),
          (Dv : Divisor K F) =
            Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1 ∧
          (pts (Pic0.mk Dv)).val = x.val ≫ aj.val := by
  obtain ⟨D, rep, a, smooth, proper, connected, origin, _, points, add, differences⟩ :=
    CurveModel.exists_representsRelSubPic_abelJacobi_of_isAlgClosed K F M s
  let P := algEquivZeroGroupCut M.toBase s
  let G := RepresentsRelSubPic.relativeGroupLaw (P := P) rep
  have family : SmoothProperConnectedFamily D.toBase :=
    ⟨smooth, proper, fun x => Scheme.Hom.isConnected_preimage_singleton D.toBase x⟩
  have unit : s.val ≫ a.val = (G.one (𝟙 _)).val :=
    origin.trans (RepresentsRelSubPic.relativeGroupLaw_one (P := P) rep).symm
  have comm : G.IsCommutative := RepresentsRelSubPic.relativeGroupLaw_isCommutative (P := P) rep
  exact ⟨D.P, D.toBase, G, a, points, family.withLaw G, comm, unit, add, differences⟩

end AlgebraicCurve.Pic0
