/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.GroupLaw.BaseChangeRelativeGroupLawMulCompat

/-! # Equality of relative group laws after base change -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

namespace JacobianVarieties.Picard.Proofs.GroupLawBaseChange.GoodReductionJacobian.RelativeGroupLaw

theorem ext_of_mul {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G G' : RelativeGroupLaw R f)
    (h : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G'.mul t x y) :
    G = G' := by
  have unit {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) : G.one t = G'.one t :=
    (G'.mul_one t (G.one t)).symm.trans ((h t _ _).symm.trans (G.one_mul t _))
  have inverse {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t f) :
      G.inv t x = G'.inv t x := by
    calc
      _ = G.mul t (G.inv t x) (G.one t) := (G.mul_one t _).symm
      _ = G.mul t (G.inv t x) (G.mul t x (G'.inv t x)) := by
        rw [h t x, G'.mul_inv_cancel, unit]
      _ = G'.inv t x := by rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul]
  have mul : @G.mul = @G'.mul := by
    funext T t x y
    exact h t x y
  have one : @G.one = @G'.one := by
    funext T t
    exact unit t
  have inv : @G.inv = @G'.inv := by
    funext T t x
    exact inverse t x
  cases G
  cases G'
  dsimp only at mul one inv
  cases mul
  cases one
  cases inv
  rfl

end JacobianVarieties.Picard.Proofs.GroupLawBaseChange.GoodReductionJacobian.RelativeGroupLaw

namespace AlgebraicGeometry.RelPicard

open JacobianVarieties.Picard.Proofs.GroupLawBaseChange.GoodReductionJacobian.RelativeGroupLaw in
theorem relativeGroupLaw_baseChange_eq
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (R' : Type u) [CommRing R'] [Algebra R R']
    (h' : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε)
      (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε)) (D.baseChange R'))
    (hP : Nonempty (h'.poincare.L ≅ (BaseChange.ofR c ε R'
      (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R R'), pullback.condition⟩)).L)) :
    RepresentsRelSubPic.relativeGroupLaw
        (P := algEquivZeroGroupCut (baseChange R c R') (sectionBaseChange R' ε)) h' =
      (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).baseChange
        (specMap R R') :=
  ext_of_mul _ _
    (RepresentsRelSubPic.relativeGroupLaw_mul_eq_baseChange_mul_of_nonempty_poincare_iso_ofR
      R c ε D h R' h' hP)

end AlgebraicGeometry.RelPicard
