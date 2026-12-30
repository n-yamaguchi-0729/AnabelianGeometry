/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers

/-!
# Powers and tensor powers of the Poincare bundle

Pullback along a power of a point agrees with the corresponding tensor power of the Poincare bundle.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

universe u


open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry
open _root_.NeronModelInfra
open _root_.GoodReductionJacobian


open scoped CategoryTheory.MonObj

theorem nonempty_poincare_pullbackAlong_pow_iso_tensorPow
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {P : SubPicGroupCondition c ε} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε P.toSubPicCondition D)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t D.toBase) (n : ℕ) :
    let _ := h.relativeGroupLaw.pointGroup t
    Nonempty ((h.poincare.pullbackAlong (a ^ n)).L ≅
      (h.poincare.pullbackAlong a).L.tensorPow n) := by
  intro pointGroup
  let _ := P.commGroupObj (Opposite.op (Over.mk t))
  let underlying :
      (relSubPicPresheaf c ε P.toSubPicCondition).obj (Opposite.op (Over.mk t)) →*
        Skeleton (pullback c t).Modules :=
    { toFun := fun x => Quotient.liftOn x.val (fun M => toSkeleton M.L)
        (fun _ _ hMN => toSkeleton_eq_toSkeleton_iff.mpr hMN)
      map_one' := Skeleton.one_eq.symm
      map_mul' := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        induction x using Quotient.ind
        induction y using Quotient.ind
        exact Skeleton.toSkeleton_tensorObj _ _ }
  apply toSkeleton_eq_toSkeleton_iff.mp
  rw [Scheme.Modules.toSkeleton_tensorPow]
  exact map_pow (underlying.comp (h.pointMulEquiv t).toMonoidHom) a n
end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
end ProofImplementation
