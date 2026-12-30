/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.AbelJacobi.AbelJacobiPointClassRingBaseChange

/-! # Abel–Jacobi point classes after a field extension -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

open BaseChange

/-- The literal base change of an Abel–Jacobi morphism classifies point-minus-
basepoint bundles in the native base-changed Picard representation. The
point-class input is supplied by the joint Abel–Jacobi construction. -/
theorem abelJacobi_point_class_baseChange
    (K : Type u) [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) [IsSeparated c]
    [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c)
    (D : RelativePic0Designation K c)
    (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (aj : SchemeHomOver c D.toBase)
    (hclass : ∀ (F : Type u) [Field F]
      (s : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of K))
      (x : SchemeHomOver s c),
      Nonempty ((hD.poincare.pullbackAlong
        ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans
          ((congrArg (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint c (s ≫ ε.val)
            ((Category.assoc _ _ _).trans
              ((congrArg (s ≫ ·) ε.property).trans (Category.comp_id s)))).idealModule))
    (L : Type u) [Field L] [Algebra K L]
    (hDL : RepresentsRelSubPic (baseChange K c L) (sectionBaseChange L ε)
      (algEquivZeroCut (baseChange K c L) (sectionBaseChange L ε)) (D.baseChange L))
    (hPL : Nonempty (hDL.poincare.L ≅ (ofR c ε L
      (hD.poincare.pullbackAlong
        ⟨pullback.fst D.toBase (specMap K L), pullback.condition⟩)).L)) :
    let ajL : SchemeHomOver (baseChange K c L) (D.baseChange L).toBase :=
      ⟨pullback.lift (pullback.fst c (specMap K L) ≫ aj.val)
        (pullback.snd c (specMap K L))
        (by rw [Category.assoc, aj.property, pullback.condition]),
        pullback.lift_snd _ _ _⟩
    ∀ (F : Type u) [Field F]
      (t : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of L))
      (x : SchemeHomOver t (baseChange K c L)),
      Nonempty ((hDL.poincare.pullbackAlong
        ⟨x.val ≫ ajL.val, (Category.assoc _ _ _).trans
          ((congrArg (x.val ≫ ·) ajL.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint (baseChange K c L) x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint (baseChange K c L)
            (t ≫ (sectionBaseChange L ε).val)
            ((Category.assoc _ _ _).trans
              ((congrArg (t ≫ ·) (sectionBaseChange L ε).property).trans
                (Category.comp_id t)))).idealModule) :=
  abelJacobi_point_class_baseChange_of_commRing K c ε D hD aj hclass L hDL hPL

end AlgebraicGeometry.RelPicard
