/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityPullbackMulIso
public import Nyll.JacobianVarieties.Picard.Rigidification.PoincareRigidifiedNormBaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange

/-! # Multiplication in the relative Picard group after base change -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

open JacobianVarieties.Picard.Proofs.FibreNormPoincare.G7PinBC (poincareOfRIso)

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

theorem relativeGroupLaw_mul_eq_baseChange_mul_of_nonempty_poincare_iso_ofR
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (R' : Type u) [CommRing R'] [Algebra R R']
    (h' : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε)
        (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε)) (D.baseChange R'))
    (hP : Nonempty (h'.poincare.L ≅ (BaseChange.ofR c ε R'
        (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R R'), pullback.condition⟩)).L)) :
    ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
        (x y : SchemeHomOver t' (D.baseChange R').toBase),
      (RepresentsRelSubPic.relativeGroupLaw
          (P := algEquivZeroGroupCut (baseChange R c R') (sectionBaseChange R' ε)) h').mul t' x y =
        ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).baseChange
          (specMap R R')).mul t' x y := by
  intro T t x y
  let G := relativeGroupLaw (P := algEquivZeroGroupCut c ε) h
  let a := RelativeGroupLaw.baseChangePointToBase (specMap R R') x
  let b := RelativeGroupLaw.baseChangePointToBase (specMap R R') y
  let z := (G.baseChange (specMap R R')).mul t x y
  let F := Scheme.Modules.pullback (BaseChange.κ c R' t).hom
  let eval := poincareOfRIso c ε R' D h h' hP t
  have projected : (h'.poincare.pullbackAlong z).L ≅
      F.obj (h.poincare.pullbackAlong (G.mul _ a b)).L := by
    have eq := RelativeGroupLaw.baseChangePointToBase_mul (specMap R R') G t x y
    exact eval z ≪≫ F.mapIso (eqToIso (congrArg
      (fun u : SchemeHomOver (t ≫ specMap R R') D.toBase => (h.poincare.pullbackAlong u).L) eq))
  have product := h.nonempty_pullbackAlong_mul_iso (P := algEquivZeroGroupCut c ε) _ a b
  have product' := h'.nonempty_pullbackAlong_mul_iso
    (P := algEquivZeroGroupCut (baseChange R c R') (sectionBaseChange R' ε)) t x y
  apply h'.ext_of_iso
  exact ⟨product'.some ≪≫ (eval x ⊗ᵢ eval y) ≪≫
    (Scheme.Modules.pullbackTensorObjIso (BaseChange.κ c R' t).hom _ _).symm ≪≫
    F.mapIso product.some.symm ≪≫ projected.symm⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
