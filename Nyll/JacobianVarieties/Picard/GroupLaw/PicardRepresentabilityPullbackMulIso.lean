/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup

import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.PicardRepresentabilityPoincarePullbackMulIso

/-!
Pulling the Poincare bundle back along multiplication gives the tensor product of its pullbacks.
-/
@[expose] public section

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open CategoryTheory CategoryTheory.MonoidalCategory NeronModelInfra GoodReductionJacobian

universe u

theorem nonempty_pullbackAlong_mul_iso
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {P : SubPicGroupCondition c ε} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε P.toSubPicCondition D)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (a b : SchemeHomOver t D.toBase) :
    Nonempty ((h.poincare.pullbackAlong (h.relativeGroupLaw.mul t a b)).L ≅
      (h.poincare.pullbackAlong a).L ⊗ (h.poincare.pullbackAlong b).L) := by
  let _ := h.grpObj
  exact h.nonempty_poincare_pullbackAlong_mul_iso
    (schemeHomOverToOverHom a) (schemeHomOverToOverHom b)

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
