/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Designation
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover

public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumber
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

public import Nyll.JacobianVarieties.Picard.Representability.PullbackOneIso

/-! # The rigidified class of a point in the reduction kernel -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

namespace AlgebraicGeometry.RelPicard

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}

/-- Retain the representative before passing to the quotient. -/
def RepresentsRelSubPic.kernelRepresentative
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (A : Type u) [CommRing A] [Algebra R A]
    (x : SchemeHomOver (Scheme.TwoAffineOpenCover.specMap R (DualNumber A)) D.toBase)
    (hx : dualNumberReduction R A ≫ x.val =
      ((h.relativeGroupLaw (P := algEquivZeroGroupCut c ε)).one
        (Scheme.TwoAffineOpenCover.specMap R A)).val) : RigKerDualNumber.Carrier c ε A := by
  refine ⟨h.poincare.pullbackAlong x, ?_⟩
  have reduced : postComp x (dualNumberReductionOver R A) =
      (h.relativeGroupLaw (P := algEquivZeroGroupCut c ε)).one
        (Scheme.TwoAffineOpenCover.specMap R A) := Subtype.ext hx
  have unit := h.nonempty_pullbackAlong_one_iso (P := algEquivZeroGroupCut c ε)
    (Scheme.TwoAffineOpenCover.specMap R A)
  rw [← reduced] at unit
  exact unit.map (fun i => h.poincare.pullbackAlongPullbackAlongIso x _ ≪≫ i)

/-- Send an infinitesimal point to its rigidified bundle class. -/
noncomputable def RepresentsRelSubPic.kerPointsToRigKer
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (A : Type u) [CommRing A] [Algebra R A] :
    let L := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h
    { x : SchemeHomOver (Scheme.TwoAffineOpenCover.specMap R (DualNumber A)) D.toBase //
        dualNumberReduction R A ≫ x.val = (L.one (Scheme.TwoAffineOpenCover.specMap R A)).val } →
      RigKerDualNumber c ε A :=
  fun x => Quotient.mk _ (h.kernelRepresentative A x.val x.property)

theorem RepresentsRelSubPic.kerPointsToRigKer_eq_mk
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (A : Type u) [CommRing A] [Algebra R A] :
    let L := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h
    ∀ x : { x : SchemeHomOver (Scheme.TwoAffineOpenCover.specMap R (DualNumber A)) D.toBase //
        dualNumberReduction R A ≫ x.val = (L.one (Scheme.TwoAffineOpenCover.specMap R A)).val },
      ∃ M : RigKerDualNumber.Carrier c ε A,
        h.kerPointsToRigKer A x = Quotient.mk _ M ∧ M.val = h.poincare.pullbackAlong x.val :=
  fun x => ⟨h.kernelRepresentative A x.val x.property, rfl, rfl⟩

theorem RepresentsRelSubPic.nonempty_iso_of_mk_eq_kerPointsToRigKer
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (A : Type u) [CommRing A] [Algebra R A] :
    let L := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h
    ∀ (x : { x : SchemeHomOver (Scheme.TwoAffineOpenCover.specMap R (DualNumber A)) D.toBase //
        dualNumberReduction R A ≫ x.val = (L.one (Scheme.TwoAffineOpenCover.specMap R A)).val })
      (M : RigKerDualNumber.Carrier c ε A),
      Quotient.mk _ M = h.kerPointsToRigKer A x →
        Nonempty (M.val.L ≅ (h.poincare.pullbackAlong x.val).L) := by
  intro L x M eq
  change Quotient.mk _ M = Quotient.mk _ (h.kernelRepresentative A x.val x.property) at eq
  exact Quotient.exact eq

end AlgebraicGeometry.RelPicard
