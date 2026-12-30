/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Rigidification.PoincareRigidifiedNormBaseChange
import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorFpqcGluing
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackFoldrTwistIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealComapOpenImmersion

/-! # Pullback of the Poincaré bundle and tensoring with an ideal -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve
open JacobianVarieties.Picard.Proofs.FibreNormPoincare.G7PinBC

namespace AlgebraicGeometry.RelPicard

/-- A product isomorphism identifying two sections identifies both of their divisor modules. -/
theorem graphModulesOverIso {S T C Y : Scheme.{u}} {c : C ⟶ S} [IsSeparated c]
    {y : Y ⟶ T} [IsSeparated y] [SmoothOfRelativeDimension 1 y] {t : T ⟶ S}
    (j : Y ⟶ C) (e : pullback y (𝟙 T) ≅ pullback c t)
    (fst : e.hom ≫ pullback.fst c t = pullback.fst y (𝟙 _) ≫ j)
    (snd : e.hom ≫ pullback.snd c t = pullback.snd y (𝟙 _))
    (v : SchemeHomOver (𝟙 T) y) (u : SchemeHomOver t c) (w : v.val ≫ j = u.val) :
    let A := RelEffCartierDiv.ofPoint y v.val v.property
    let B := RelEffCartierDiv.ofPoint c u.val u.property
    Scheme.Modules.TwistComparison.Correspond e.hom B.lineBundle A.lineBundle ∧
    Scheme.Modules.TwistComparison.Correspond e.hom B.idealModule A.idealModule := by
  intro A B
  have square : IsPullback (graphOver y v.val v.property) (𝟙 T) e.hom
      (graphOver c u.val u.property) := by
    apply IsPullback.of_vert_isIso
    constructor
    rw [Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, fst, graphOver_fst_assoc, w, graphOver_fst]
    · rw [Category.assoc, snd, graphOver_snd, graphOver_snd]
  have eq : B.I.comap e.hom = A.I :=
    (Stacks.Hilbert.ker_of_isPullback square).symm
  have back : A.I.comap e.inv = B.I := by
    rw [← eq, ← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have line : B.I.IsInvertible := back ▸ A.isInvertible_I.comap_of_isOpenImmersion e.inv
  exact Scheme.Modules.TwistComparison.both e.hom line A.isInvertible_I eq

theorem nonempty_poincare_pullbackAlong_iso_lineBundle_tensor_idealModule_of_abelJacobi_baseChange
    {R : Type u} [CommRing R] {X : Scheme.{u}} (cX : X ⟶ Spec (CommRingCat.of R)) [IsSeparated cX]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) cX)
    (D : RelativePic0Designation R cX) (hrep : RepresentsRelSubPic cX ε (algEquivZeroCut cX ε) D)
    (L' : Type u) [CommRing L'] [Algebra R L'] (k' : Type u) [Field k'] [Algebra R k'] [Algebra L'
      k'] [IsScalarTower R L' k']
    [SmoothOfRelativeDimension 1 (baseChange R cX k')]
    (hDL : RepresentsRelSubPic (baseChange R cX L') (sectionBaseChange L' ε)
      (algEquivZeroCut (baseChange R cX L') (sectionBaseChange L' ε)) (D.baseChange L'))
    (hPL : Nonempty (hDL.poincare.L ≅ (BaseChange.ofR cX ε L'
      (hrep.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R L'), pullback.condition⟩)).L))
    (hrepQ : RepresentsRelSubPic (baseChange R cX k') (sectionBaseChange k' ε)
      (algEquivZeroCut (baseChange R cX k') (sectionBaseChange k' ε)) (D.baseChange k'))
    (ajL : SchemeHomOver (baseChange R cX L') (D.baseChange L').toBase)
    (hajL : ∀ (x : SchemeHomOver (specMap L' k') (baseChange R cX L')),
      Nonempty ((hDL.poincare.pullbackAlong
          ⟨x.val ≫ ajL.val, (Category.assoc _ _ _).trans ((congrArg
            (x.val ≫ ·) ajL.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint (baseChange R cX L') x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint (baseChange R cX L') (specMap L' k' ≫ (sectionBaseChange L'
            ε).val)
            ((Category.assoc _ _ _).trans ((congrArg (specMap L' k' ≫ ·) (sectionBaseChange L'
              ε).property).trans
              (Category.comp_id _)))).idealModule))
    (kL : pullback cX (specMap R k') ⟶ pullback cX (specMap R L'))
    (hkL₁ : kL ≫ pullback.fst _ _ = pullback.fst _ _) (hkL₂ : kL ≫ pullback.snd _ _ = pullback.snd
      _ _ ≫ specMap L' k')
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k'))) (baseChange R cX k'))
    (G : SchemeHomOver (specMap R k') D.toBase) (hG : G.val = P.val ≫ kL ≫ ajL.val ≫ pullback.fst
      D.toBase (specMap R L'))
    (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of k'))) (D.baseChange k').toBase)
    (isoΘ : Nonempty ((hrep.poincare.pullbackAlong G).L ≅
      (Scheme.Modules.pullback (BaseChange.κ cX k' (𝟙 (Spec (CommRingCat.of k')))).inv).obj
        (hrepQ.poincare.pullbackAlong g).L)) :
    Nonempty ((hrepQ.poincare.pullbackAlong g).L ≅
      (RelEffCartierDiv.ofPoint (baseChange R cX k') P.val P.property).lineBundle ⊗
        (RelEffCartierDiv.ofPoint (baseChange R cX k') (sectionBaseChange k' ε).val
          (sectionBaseChange k' ε).property).idealModule) := by
  let a := specMap L' k'
  let c := baseChange R cX L'
  let y := baseChange R cX k'
  have tower : a ≫ specMap R L' = specMap R k' := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have sq : IsPullback kL y c a := by
    refine IsPullback.of_right ?_ hkL₂ (IsPullback.of_hasPullback cX (specMap R L'))
    rw [hkL₁, tower]
    exact IsPullback.of_hasPullback _ _
  let e := asIso (pullback.fst y (𝟙 _)) ≪≫ sq.isoPullback
  have fst : e.hom ≫ pullback.fst c a = pullback.fst y (𝟙 _) ≫ kL :=
    (Category.assoc _ _ _).trans (congrArg (pullback.fst y (𝟙 _) ≫ ·) sq.isoPullback_hom_fst)
  have snd : e.hom ≫ pullback.snd c a = pullback.snd y (𝟙 _) :=
    (Category.assoc _ _ _).trans ((congrArg (pullback.fst y (𝟙 _) ≫ ·) sq.isoPullback_hom_snd).trans
      (pullback.condition.trans (Category.comp_id _)))
  let x : SchemeHomOver a c := ⟨P.val ≫ kL, by
    rw [Category.assoc, sq.w, ← Category.assoc, P.property, Category.id_comp]⟩
  let o : SchemeHomOver a c := ⟨a ≫ (sectionBaseChange L' ε).val, by
    rw [Category.assoc, (sectionBaseChange L' ε).property, Category.comp_id]⟩
  have origin : (sectionBaseChange k' ε).val ≫ kL = o.val := by
    change _ = a ≫ (sectionBaseChange L' ε).val
    apply pullback.hom_ext
    · rw [Category.assoc, hkL₁, sectionBaseChange_coe_fst, Category.assoc,
        sectionBaseChange_coe_fst, ← Category.assoc, tower]
    · rw [Category.assoc, hkL₂, ← Category.assoc, sectionBaseChange_coe_snd, Category.assoc,
        sectionBaseChange_coe_snd, Category.id_comp, Category.comp_id]
  obtain ⟨model⟩ := Scheme.Modules.TwistComparison.pair e.hom
    (graphModulesOverIso kL e fst snd P x rfl).1
    (graphModulesOverIso kL e fst snd (sectionBaseChange k' ε) o origin).2
  let b := postComp ajL x
  let h := fstPoint cX L' D a b
  let l := (BaseChange.κ cX L' a).hom
  let r := (BaseChange.κ cX k' (𝟙 _)).hom
  have point : h.val = G.val := by
    change ((P.val ≫ kL) ≫ ajL.val) ≫ pullback.fst D.toBase (specMap R L') = G.val
    refine Eq.trans (Category.assoc _ _ _) ?_
    exact (Category.assoc P.val kL _).trans hG.symm
  have commute : (e.hom ≫ l) ≫ baseChangeSnd cX h = r ≫ baseChangeSnd cX G := by
    apply pullback.hom_ext
    · dsimp only [l, r]
      erw [Category.assoc, Category.assoc, baseChangeSnd_over_curve, BaseChange.κ_hom_fst,
        ← Category.assoc, fst, Category.assoc, hkL₁, Category.assoc, baseChangeSnd_over_curve]
      exact (BaseChange.κ_hom_fst cX k' (𝟙 _)).symm
    · have left := BaseChange.κ_hom_snd cX L' a
      have right := BaseChange.κ_hom_snd cX k' (𝟙 _)
      have factor := (Category.assoc e.hom l _).trans
        ((congrArg (e.hom ≫ ·) left).trans snd)
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((e.hom ≫ l) ≫ ·) (baseChangeSnd_over_test cX h)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg₂ (· ≫ ·) factor point).trans ?_
      refine (congrArg (· ≫ G.val) right.symm).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (r ≫ ·) (baseChangeSnd_over_test cX G).symm).trans
        (Category.assoc _ _ _).symm
  have orig := Scheme.Modules.isoPullbackInvOfIso (BaseChange.κ cX k' (𝟙 _)).symm
    (N := (hrepQ.poincare.pullbackAlong g).L) isoΘ.some
  have desc := poincareOfRIso cX ε L' D hrep hDL hPL a b
  exact ⟨orig ≪≫ (Stacks.Cech.pullbackSquareIso _ _ _ _ commute hrep.poincare.L).symm ≪≫
    ((Scheme.Modules.pullbackComp e.hom l).app (hrep.poincare.pullbackAlong h).L).symm ≪≫
    (Scheme.Modules.pullback e.hom).mapIso (desc.symm ≪≫ (hajL x).some) ≪≫ model⟩

end AlgebraicGeometry.RelPicard
