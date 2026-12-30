/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup

import Mathlib.CategoryTheory.Skeletal

/-!
Compare the Poincare bundle along multiplication with the tensor product of its two pullbacks.
-/
@[expose] public section

section ProofImplementation

namespace JacobianVarieties.Picard.Proofs
namespace RepresentsRelSubPic_nonempty_poincare_pullbackAlong_mul_iso

universe u

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.RelPicard
open _root_.NeronModelInfra
open _root_.GoodReductionJacobian

open scoped CategoryTheory.MonObj

theorem
    _root_.AlgebraicGeometry.RelPicard.RepresentsRelSubPic.nonempty_poincare_pullbackAlong_mul_iso
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {P : SubPicGroupCondition c ε} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε P.toSubPicCondition D)
    {T : Over (Spec (CommRingCat.of R))} (a b : T ⟶ Over.mk D.toBase) :
    let _ : GrpObj (Over.mk D.toBase) := h.grpObj
    Nonempty ((h.poincare.pullbackAlong ⟨(a * b).left, Over.w (a * b)⟩).L ≅
      ((h.poincare.pullbackAlong ⟨a.left, Over.w a⟩).tensor (h.poincare.pullbackAlong ⟨b.left,
        Over.w b⟩)).L) := by
  intro groupObject
  let _ := h.relativeGroupLaw.pointGroup T.hom
  let _ := P.commGroupObj (Opposite.op (Over.mk T.hom))
  let e := h.pointMulEquiv T.hom
  let underlying (q : RigidifiedLineBundle.Classes c ε T.hom) :
      Skeleton (pullback c T.hom).Modules :=
    Quotient.liftOn q (fun L => toSkeleton L.L)
      (fun _ _ hij => toSkeleton_eq_toSkeleton_iff.mpr hij)
  let x : SchemeHomOver T.hom D.toBase := ⟨a.left, Over.w a⟩
  let y : SchemeHomOver T.hom D.toBase := ⟨b.left, Over.w b⟩
  exact toSkeleton_eq_toSkeleton_iff.mp (congrArg (fun q => underlying q.val) (map_mul e x y))
end JacobianVarieties.Picard.Proofs.RepresentsRelSubPic_nonempty_poincare_pullbackAlong_mul_iso
end ProofImplementation
