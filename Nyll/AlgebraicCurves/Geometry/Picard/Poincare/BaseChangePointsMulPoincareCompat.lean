/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.BaseChange.Points
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.RelativePic0DesignationBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.PicardRepresentabilityPoincarePullbackMulIso

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange

import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# Base change of Picard points and the Poincare bundle

Compare points, multiplication, and the Poincare bundle after changing the base ring.
-/
@[expose] public section

section ProofImplementation

namespace AlgebraicGeometry.RelPicard

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.SmoothProperCurve
open NeronModelInfra
open GoodReductionJacobian
open AlgebraicGeometry.RelPicard.BaseChange

open scoped CategoryTheory.MonObj

theorem baseChange_points_mul_poincare_compat
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (R' : Type u) [CommRing R'] [Algebra R R']
    (h' : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε)
      (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε)) (D.baseChange R'))
    (hP : Nonempty (h'.poincare.L ≅ (BaseChange.ofR c ε R'
      (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R R'), pullback.condition⟩)).L)) :
    let : GrpObj (Over.mk (D.baseChange R').toBase) :=
      (show RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε)
      (algEquivZeroGroupCut (baseChange R c R') (sectionBaseChange R' ε)).toSubPicCondition
        (D.baseChange R') from h').grpObj
    ∃ Θ : (Over.mk (𝟙 (Spec (CommRingCat.of R'))) ⟶ Over.mk (D.baseChange R').toBase) ≃
        SchemeHomOver (specMap R R') D.toBase,
      (∀ a, (Θ a).val = a.left ≫ pullback.fst D.toBase (specMap R R')) ∧
      (∀ a b, Θ (a * b) =
        (show RepresentsRelSubPic c ε (algEquivZeroGroupCut c ε).toSubPicCondition D
            from h).relativeGroupLaw.mul
          (specMap R R') (Θ a) (Θ b)) ∧
      ∀ a, Nonempty ((h.poincare.pullbackAlong (Θ a)).L ≅
        (Scheme.Modules.pullback (BaseChange.κ c R' (𝟙 (Spec (CommRingCat.of R')))).inv).obj
          (h'.poincare.pullbackAlong
            (⟨a.left, Over.w a⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R')))
                (D.baseChange R').toBase)).L) := by
  classical
  intro baseChangeGroup
  let t := 𝟙 (Spec (CommRingCat.of R'))
  let baseMap := specMap R R'
  let pt := (triangleEquiv t (D.baseChange R').toBase).symm
  let adjustBase : SchemeHomOver (t ≫ baseMap) D.toBase ≃ SchemeHomOver baseMap D.toBase :=
    { toFun := SchemeHomOver.castBase (Category.id_comp baseMap)
      invFun := SchemeHomOver.castBase (Category.id_comp baseMap).symm
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  let changePoint := pt.trans
    ((GoodReductionJacobian.RelativeGroupLaw.baseChangePointEquiv baseMap (f := D.toBase) t).trans
      adjustBase)
  let projection : SchemeHomOver ((D.baseChange R').toBase ≫ baseMap) D.toBase :=
    ⟨pullback.fst D.toBase baseMap, pullback.condition⟩
  let F := Scheme.Modules.pullback (κ c R' t).inv
  have comparison (a : Over.mk t ⟶ Over.mk (D.baseChange R').toBase) :
      F.obj (h'.poincare.pullbackAlong (pt a)).L ≅ (h.poincare.pullbackAlong
        (changePoint a)).L := by
    let p := pt a
    have square : (κ c R' t).inv ≫ baseChangeSnd (baseChange R c R') p ≫
        (κ c R' (D.baseChange R').toBase).hom = baseChangeSnd c (overR R' p) := by
      rw [← Category.assoc, ← baseChangeSnd_κ_inv c R' p, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    let M := h.poincare.pullbackAlong projection
    exact F.mapIso ((Scheme.Modules.pullback (baseChangeSnd
      (baseChange R c R') p)).mapIso hP.some) ≪≫
      F.mapIso ((Scheme.Modules.pullbackComp _ _).app M.L) ≪≫
      (Scheme.Modules.pullbackComp _ _).app M.L ≪≫
      (Scheme.Modules.pullbackCongr square).app M.L ≪≫
      h.poincare.pullbackAlongPullbackAlongIso projection (overR R' p)
  refine ⟨changePoint, fun a => rfl, fun a b => ?_, fun a => ⟨(comparison a).symm⟩⟩
  let transport := Skeleton.monoidHom (Scheme.Modules.pullback (κ c R' t).inv)
  let extended (x : Over.mk t ⟶ Over.mk (D.baseChange R').toBase) :=
    toSkeleton (h'.poincare.pullbackAlong (pt x)).L
  let original (x : SchemeHomOver baseMap D.toBase) :
      Skeleton (pullback c (t ≫ specMap R R')).Modules :=
    toSkeleton (h.poincare.pullbackAlong x).L
  have compareClass (x : Over.mk t ⟶ Over.mk (D.baseChange R').toBase) :
      transport (extended x) = original (changePoint x) :=
    (skeleton_skeletal _ ⟨(F.toSkeletonFunctorCompMapSkeletonIso).app _⟩).trans
      (toSkeleton_eq_toSkeleton_iff.mpr ⟨comparison x⟩)
  let hG : RepresentsRelSubPic c ε (algEquivZeroGroupCut c ε).toSubPicCondition D := h
  let hG' : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε)
      (algEquivZeroGroupCut (baseChange R c R') (sectionBaseChange R' ε)).toSubPicCondition
        (D.baseChange R') := h'
  have originalMul : original (hG.relativeGroupLaw.mul baseMap (changePoint a) (changePoint b)) =
      original (changePoint a) * original (changePoint b) :=
    (toSkeleton_eq_toSkeleton_iff.mpr (hG.nonempty_poincare_pullbackAlong_mul_iso
      (schemeHomOverToOverHom (changePoint a)) (schemeHomOverToOverHom (changePoint b)))).trans
      (Skeleton.toSkeleton_tensorObj _ _)
  have extendedMul : extended (a * b) = extended a * extended b :=
    (toSkeleton_eq_toSkeleton_iff.mpr (hG'.nonempty_poincare_pullbackAlong_mul_iso a b)).trans
      (Skeleton.toSkeleton_tensorObj _ _)
  apply h.ext_of_iso baseMap
  apply toSkeleton_eq_toSkeleton_iff.mp
  change original (changePoint (a * b)) =
    original (hG.relativeGroupLaw.mul baseMap (changePoint a) (changePoint b))
  rw [← compareClass (a * b), extendedMul, map_mul, compareClass a, compareClass b, originalMul]
end AlgebraicGeometry.RelPicard
end ProofImplementation
