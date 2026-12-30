/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.RingTheory.Localization.RationalLocalization
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumber

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.JacobianVarieties.Picard.Representability.RepresentsRelSubPicKerPoints

/-!
The identification of infinitesimal kernel points with rigidified line bundles preserves
multiplication.
-/
@[expose] public section

namespace AlgebraicGeometry.RelPicard

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

theorem RepresentsRelSubPic.kerPointsToRigKer_mul
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) (A : Type u) [CommRing A] [Algebra R A] :
    let L := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h
    ∀ (x y : { x : SchemeHomOver (Scheme.TwoAffineOpenCover.specMap R (DualNumber A)) D.toBase //
        dualNumberReduction R A ≫ x.val = (L.one (Scheme.TwoAffineOpenCover.specMap R A)).val })
      (hxy : dualNumberReduction R A ≫ (L.mul _ x.val y.val).val =
        (L.one (Scheme.TwoAffineOpenCover.specMap R A)).val),
      h.kerPointsToRigKer A ⟨L.mul _ x.val y.val, hxy⟩ =
        RigKerDualNumber.mul c ε A (h.kerPointsToRigKer A x) (h.kerPointsToRigKer A y) := by
  intro L x y hxy
  let stage := Scheme.TwoAffineOpenCover.specMap R (DualNumber A)
  let P := algEquivZeroGroupCut c ε
  let := L.pointGroup stage
  let : CommGroup ((relSubPicPresheaf c ε P.toSubPicCondition).obj (Opposite.op (Over.mk stage))) :=
    P.commGroupObj (Opposite.op (Over.mk stage))
  apply Quotient.sound
  change Nonempty ((h.poincare.pullbackAlong (L.mul stage x.val y.val)).L ≅
    ((h.poincare.pullbackAlong x.val).tensor (h.poincare.pullbackAlong y.val)).L)
  have represented := congrArg Subtype.val ((h.pointMulEquiv (P := P) stage).map_mul x.val y.val)
  exact Quotient.exact represented

end AlgebraicGeometry.RelPicard
