/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup

import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.PicardRepresentabilityPoincarePullbackOneIso

/-!
Pulling the Poincare bundle back along the identity section gives the unit line bundle.
-/
@[expose] public section

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open CategoryTheory NeronModelInfra GoodReductionJacobian

universe u

theorem nonempty_pullbackAlong_one_iso
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {P : SubPicGroupCondition c ε} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε P.toSubPicCondition D)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    Nonempty ((h.poincare.pullbackAlong (h.relativeGroupLaw.one t)).L ≅
      (RigidifiedLineBundle.unit (c := c) (ε := ε) t).L) := by
  let _ := h.grpObj
  exact h.nonempty_poincare_pullbackAlong_one_iso (Over.mk t)

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
