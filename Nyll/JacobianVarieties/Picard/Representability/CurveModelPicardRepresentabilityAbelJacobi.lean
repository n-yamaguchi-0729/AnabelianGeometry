/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Pic0EquivPointsPicardRepresentability
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Existence
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralAlgClosed

/-! # The Abel–Jacobi map for a curve model -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

open AlgebraicCurve

namespace JacobianVarieties.Picard.Proofs.CurveModelAbelJacobi.P2mJacK

export JacobianVarieties.Picard.Proofs.Pic0PointsAbelJacobi.AlgebraicGeometry.RelPicard.DictGlue
  (essFiniteType_of_curveModel)

variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]

theorem single_sub_single_mem_degZero [IsAlgClosed K] [IsCurveOver K F] (v w : Place K F) :
    Finsupp.single v (1 : ℤ) - Finsupp.single w 1 ∈ Divisor.degZero (K := K) (F := F) := by
  have one (x : Place K F) : Divisor.degree (Finsupp.single x 1) = 1 := by
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  exact Divisor.mem_degZero.mpr ((map_sub _ _ _).trans (sub_eq_zero.mpr
    ((one v).trans (one w).symm)))

end JacobianVarieties.Picard.Proofs.CurveModelAbelJacobi.P2mJacK

namespace AlgebraicCurve.CurveModel

theorem exists_representsRelSubPic_abelJacobi_of_isAlgClosed
    (K : Type u) [Field K] [IsAlgClosed K] (F : Type v) [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F)
    (s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _}) :
    ∃ (D : RelativePic0Designation K M.toBase)
      (h : RepresentsRelSubPic M.toBase s (algEquivZeroCut M.toBase s) D)
      (aj : SchemeHomOver M.toBase D.toBase),
      Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase ∧
      s.val ≫ aj.val = D.zeroSection ∧
      (∀ (K' : Type u) [Field K'] (t : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K))
          (x : SchemeHomOver t M.toBase),
        Nonempty ((h.poincare.pullbackAlong
            ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans ((congrArg
              (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
          (RelEffCartierDiv.ofPoint M.toBase x.val x.property).lineBundle ⊗
            (RelEffCartierDiv.ofPoint M.toBase (t ≫ s.val)
              ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) s.property).trans (Category.comp_id
                t)))).idealModule)) ∧
      ∃ pts : Pic0 K F ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) D.toBase,
        (∀ x y : Pic0 K F, pts (x + y) =
          (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase s) h).mul _
            (pts x) (pts y)) ∧
        ∀ x : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _},
          ∃ Dv : Divisor.degZero (K := K) (F := F),
            (Dv : Divisor K F) =
              Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1 ∧
            (pts (Pic0.mk Dv)).val = x.val ≫ aj.val := by
  have : GeometricallyIntegral M.toBase := geometricallyIntegral_of_isAlgClosed M.toBase
  obtain ⟨D, ⟨h⟩, smooth, proper, connected⟩ := exists_representsRelSubPic_of_field K M.toBase s
  obtain ⟨aj, anchor, fibres⟩ := exists_abelJacobi_of_representsRelSubPic K M.toBase s D h
  have points := (exists_pic0_equiv_points_of_representsRelSubPic_of_abelJacobi
    K M.toBase s D h smooth proper connected aj fibres).2 K (RingHom.id K) F M
  rw [CommRingCat.ofHom_id, Spec.map_id] at points
  have : IsIso (toProdSpec M.toBase) :=
    ⟨pullback.fst _ _, toProdSpec_fst M.toBase, fst_toProdSpec M.toBase⟩
  obtain ⟨pts, add, difference⟩ := points (toProdSpec M.toBase) (pullback.lift_snd _ _ _)
  refine ⟨D, h, aj, smooth, proper, connected, anchor, fibres, pts, add, ?_⟩
  intro x
  have base : s.val ≫ toProdSpec M.toBase ≫ pullback.fst M.toBase (𝟙 _) = 𝟙 _ ≫ s.val := by
    rw [toProdSpec_fst, Category.comp_id, Category.id_comp]
  obtain ⟨d, formula, atPoint⟩ := difference x s base
  refine ⟨d, formula, ?_⟩
  rw [atPoint, ← Category.assoc (toProdSpec M.toBase), toProdSpec_fst, Category.id_comp]

end AlgebraicCurve.CurveModel
