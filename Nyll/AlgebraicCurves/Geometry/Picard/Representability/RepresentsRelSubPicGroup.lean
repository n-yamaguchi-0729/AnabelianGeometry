/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.RepresentedGroups
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Designation
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual

public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
/-! # The group represented by a relative Picard condition

Use the commutative group presheaf throughout. Its represented point equivalence
gives both tensor compatibility and the image of the identity section.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory NeronModelInfra GoodReductionJacobian SchemeTheory.RepresentedGroups

open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {P : SubPicGroupCondition c ε}
  {D : RelativePic0Designation R c} (h : RepresentsRelSubPic c ε P.toSubPicCondition D)

/-- The group object obtained by representing the tensor product of bundles. -/
abbrev grpObj : GrpObj (Over.mk D.toBase) :=
  (CommGrpObj.ofRepresentableBy _ (relSubPicCommGrpPresheaf c ε P) h.representableBy).toGrpObj

/-- Transport the group structure to scheme morphisms over the base. -/
def relativeGroupLaw : RelativeGroupLaw R D.toBase :=
  let := h.grpObj
  relativeGroupLawOfGrpObj R D.toBase

/-- Classifying a relative point preserves multiplication. -/
def pointMulEquiv {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    let _ := h.relativeGroupLaw.pointGroup t
    let _ := P.commGroupObj (Opposite.op (Over.mk t))
    SchemeHomOver t D.toBase ≃*
      (relSubPicPresheaf c ε P.toSubPicCondition).obj (Opposite.op (Over.mk t)) := by
  intro points classes
  let := h.grpObj
  let e := pointEquiv (relSubPicCommGrpPresheaf c ε P) h.representableBy (Over.mk t)
  refine { toEquiv := (triangleEquiv t D.toBase).trans e.toEquiv, map_mul' := ?_ }
  intro x y
  change e (schemeHomOverToOverHom ((relativeGroupLawOfGrpObj R D.toBase).mul t x y)) = _
  rw [relativeGroupLawOfGrpObj_mul, schemeHomOverToOverHom_overHomToSchemeHomOver]
  exact e.map_mul _ _

theorem isCommMonObj :
    let _ := h.grpObj
    IsCommMonObj (Over.mk D.toBase) :=
  (CommGrpObj.ofRepresentableBy _ (relSubPicCommGrpPresheaf c ε P)
    h.representableBy).toIsCommMonObj

theorem relativeGroupLaw_isCommutative : h.relativeGroupLaw.IsCommutative := by
  let := h.grpObj
  intro T
  exact isCommMonObj_iff_relativeGroupLawOfGrpObj_comm.mp h.isCommMonObj

theorem relativeGroupLaw_one : (h.relativeGroupLaw.one (𝟙 _)).val = D.zeroSection := by
  let T := Over.mk (𝟙 (Spec (.of R)))
  let z : T ⟶ Over.mk D.toBase := Over.homMk D.zeroSection D.zeroSection_toBase
  let e := pointEquiv (relSubPicCommGrpPresheaf c ε P) h.representableBy T
  have origin : e z = 1 := by
    apply Subtype.ext
    exact (congrArg Subtype.val (h.pullbackClass_eq z)).trans h.atZero
  let := h.grpObj
  exact congrArg (fun f : T ⟶ Over.mk D.toBase => f.left)
    (e.injective (e.map_one.trans origin.symm))

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic

end
