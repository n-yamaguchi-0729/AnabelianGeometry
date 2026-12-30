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
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # From infinitesimal points to rigidified deformations -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover (specMap)
open GoodReductionJacobian

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 _) c} {A : Type u} [CommRing A] [Algebra R A]

/-- Every geometric test factors through reduction. Compute the restriction of a
kernel representative to such a test before passing to its geometric fibre. -/
theorem RigKerDualNumber.fibrewise (M : RigKerDualNumber.Carrier c ε A) :
    FibrewiseAlgEquivZero M.val := by
  intro k _ _ s
  let t := specMap R (DualNumber A)
  obtain ⟨a, rfl⟩ := dualNumberReduction_catches_geometric_points R A k s
  let x := a ≫ specMap R A
  let p : SchemeHomOver x (specMap R A) := ⟨a, rfl⟩
  let q := postComp (dualNumberReductionOver R A) p
  let j := (fibreIso c t q.val x q.property).hom
  let i := Scheme.Modules.pullbackAlongFactorizationIso _ j (baseChangeSnd c q)
    (fibreIso_hom_baseChangeSnd c t q.val x q.property) M.val.L
  let reduction := (M.val.pullbackAlongPullbackAlongIso (dualNumberReductionOver R A) p).symm ≪≫
    (Scheme.Modules.pullback (baseChangeSnd c p)).mapIso M.property.some ≪≫
      Scheme.Modules.pullbackUnitIso _
  let trivial := i ≪≫
    (Scheme.Modules.pullback j).mapIso reduction ≪≫ Scheme.Modules.pullbackUnitIso j
  exact (fibrewiseAlgEquivZero_unit (c := c) (ε := ε) t k q.val).of_iso
    (Scheme.Modules.pullbackUnitIso (pullback.fst (pullback.snd c t) q.val) ≪≫ trivial.symm)

theorem RepresentsRelSubPic.kerPointsToRigKer_bijective
    {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) (A : Type u) [CommRing A] [Algebra R A] :
    Function.Bijective (h.kerPointsToRigKer A) := by
  refine ⟨fun x y eq => Subtype.ext (h.ext_of_iso _ x.val y.val (Quotient.exact eq)), ?_⟩
  intro z
  refine Quotient.inductionOn z fun M => ?_
  obtain ⟨x, hx, _⟩ := h.univ _ M.val (RigKerDualNumber.fibrewise M)
  let r := dualNumberReductionOver R A
  have unit := h.nonempty_pullbackAlong_one_iso (P := algEquivZeroGroupCut c ε) (specMap R A)
  have eq := h.ext_of_iso (specMap R A) (postComp x r)
    ((h.relativeGroupLaw (P := algEquivZeroGroupCut c ε)).one (specMap R A))
    ⟨(h.poincare.pullbackAlongPullbackAlongIso x r).symm ≪≫
      (Scheme.Modules.pullback (baseChangeSnd c r)).mapIso hx.some ≪≫
      M.property.some ≪≫ unit.some.symm⟩
  exact ⟨⟨x, congrArg Subtype.val eq⟩, Quotient.sound hx⟩

end AlgebraicGeometry.RelPicard
