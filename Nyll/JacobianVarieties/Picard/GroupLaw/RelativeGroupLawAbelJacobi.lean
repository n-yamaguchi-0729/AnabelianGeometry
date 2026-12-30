/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Pic0EquivPointsPicardRepresentability

/-! The Abel–Jacobi map and the relative group law. -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

open AlgebraicCurve

namespace JacobianVarieties.Picard.Proofs.AbelJacobiGroup.AlgebraicGeometry.RelPicard.DictGlue

export JacobianVarieties.Picard.Proofs.Pic0PointsAbelJacobi.AlgebraicGeometry.RelPicard.DictGlue
  (essFiniteType_of_curveModel isConnected_fibre_of_geometricallyConnected
    nonempty_pullback_κ_inv_pointsSubBasepointModule_iso)

end JacobianVarieties.Picard.Proofs.AbelJacobiGroup.AlgebraicGeometry.RelPicard.DictGlue

namespace AlgebraicGeometry.RelPicard

theorem exists_relativeGroupLaw_abelJacobi_of_representsRelSubPic
    (R : Type u) [CommRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (hsm : Smooth D.toBase) (hpr : IsProper D.toBase) (hgc : GeometricallyConnected D.toBase) :
    ∃ (L : RelativeGroupLaw R D.toBase) (aj : SchemeHomOver c D.toBase),
      AbelianSchemePropertyBundle R D.toBase ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t D.toBase),
        L.mul t x y = L.mul t y x) ∧
      (L.one (𝟙 (Spec (CommRingCat.of R)))).val = D.zeroSection ∧
      ε.val ≫ aj.val = D.zeroSection ∧
      (∀ (k : Type u) [Field k] (t : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
          (x : SchemeHomOver t c),
        Nonempty ((h.poincare.pullbackAlong
            ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans ((congrArg
              (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
          (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
            (RelEffCartierDiv.ofPoint c (t ≫ ε.val)
              ((Category.assoc _ _ _).trans
                  ((congrArg (t ≫ ·) ε.property).trans (Category.comp_id t)))).idealModule)) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (i : R →+* K)
        (F : Type v) [Field F] [Algebra K F] [IsCurveOver K F] (M : CurveModel K F)
        (e : M.C ⟶ pullback c (Spec.map (CommRingCat.ofHom i))) [IsIso e],
        e ≫ pullback.snd c (Spec.map (CommRingCat.ofHom i)) = M.toBase →
        ∃ pts : Pic0 K F ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom i)) D.toBase,
          (∀ x y : Pic0 K F,
            pts (x + y) = L.mul (Spec.map (CommRingCat.ofHom i)) (pts x) (pts y)) ∧
          ∀ (x s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _}),
            s.val ≫ e ≫ pullback.fst c (Spec.map (CommRingCat.ofHom i)) =
              Spec.map (CommRingCat.ofHom i) ≫ ε.val →
            ∃ Dv : Divisor.degZero (K := K) (F := F),
              (Dv : Divisor K F) =
                Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1 ∧
              (pts (Pic0.mk Dv)).val =
                x.val ≫ e ≫ pullback.fst c (Spec.map (CommRingCat.ofHom i)) ≫ aj.val := by
  obtain ⟨a, origin, fibres⟩ := exists_abelJacobi_of_representsRelSubPic R c ε D h
  have dictionary := exists_pic0_equiv_points_of_representsRelSubPic_of_abelJacobi.{u, v}
    R c ε D h hsm hpr hgc a fibres
  exact ⟨h.relativeGroupLaw (P := algEquivZeroGroupCut c ε), a, dictionary.1,
    h.relativeGroupLaw_isCommutative (P := algEquivZeroGroupCut c ε),
    h.relativeGroupLaw_one (P := algEquivZeroGroupCut c ε), origin, fibres, dictionary.2⟩

end AlgebraicGeometry.RelPicard
