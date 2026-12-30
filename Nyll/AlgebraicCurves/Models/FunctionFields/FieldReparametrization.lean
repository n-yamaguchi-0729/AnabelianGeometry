/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Nyll.AlgebraicCurves.Places.Rational.Basic

/-! # Field-coordinate reparametrization of a curve model

Transport the function-field identification and places along a base-field algebra
equivalence while retaining the literal curve, structure map, and boundary points.
Use the transport of subring ranges and restrict the equivalence on places to the boundary.
-/

@[expose] public section

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace AlgebraicCurve.CurveModel

/-- Change the field coordinate, retaining the literal curve and structure map. -/
def reparametrizeField
    {K : Type u} {F : Type v} {L : Type w} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    (e : F ≃ₐ[K] L) (M : CurveModel K F) : CurveModel K L := by
  refine ofCoordinates M.toBase (e.symm.toRingEquiv.trans M.ffEquiv) ?_
    (M.placeEquiv.trans (Place.congrEquiv e.toRingEquiv e.commutes)) ?_
  · intro a
    change M.ffEquiv (e.symm (algebraMap K L a)) = _
    rw [e.symm.commutes]
    exact M.ffEquiv_algebraMap a
  · intro x
    let germ := algebraMap (M.C.presheaf.stalk x.val) M.C.functionField
    have hcomp : (e.symm.toRingEquiv.trans M.ffEquiv).symm.toRingHom.comp germ =
        e.toRingEquiv.toRingHom.comp (M.ffEquiv.symm.toRingHom.comp germ) := by
      ext y
      rfl
    rw [hcomp, ← RingHom.map_range, show (M.ffEquiv.symm.toRingHom.comp germ).range = _ from
      M.range_stalk_eq x]
    exact Subring.map_equiv_eq_comap_symm e.toRingEquiv _

/-- The same omitted closed points, with their transported places. -/
def reparametrizeFieldBoundaryEquiv
    {K : Type u} {F : Type v} {L : Type w} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    (e : F ≃ₐ[K] L) (M : CurveModel K F)
    {U : Scheme.{u}} (j : U ⟶ M.C) :
    M.openBoundaryPlaces j ≃ (M.reparametrizeField e).openBoundaryPlaces j := by
  let P := Place.congrEquiv e.toRingEquiv e.commutes
  let N := M.reparametrizeField e
  refine P.subtypeEquiv fun v ↦ ?_
  have h : N.placeEquiv (M.placeEquiv.symm v) = P v := by
    change P (M.placeEquiv (M.placeEquiv.symm v)) = P v
    rw [Equiv.apply_symm_apply]
  have hpoint : M.placeEquiv.symm v = N.placeEquiv.symm (P v) :=
    (N.placeEquiv.symm_apply_apply _).symm.trans (congrArg N.placeEquiv.symm h)
  change (M.placeEquiv.symm v).val ∉ Set.range j ↔ (N.placeEquiv.symm (P v)).val ∉ Set.range j
  rw [← hpoint]
  rfl

end AlgebraicCurve.CurveModel
