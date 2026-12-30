/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq
public import Nyll.AlgebraicCurves.Models.LocalGeometry.EqRangeStalkEq
public import Nyll.AlgebraicCurves.Models.LocalGeometry.ClosedPointRangeStalkEq
public import Nyll.AlgebraicCurves.Models.Charts.IsAffineOpenMemFinsetField

/-! # The model whose places are indexed by their centres -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicCurve.CurveModel

/-- The place model on the original smooth proper curve and its actual function field. -/
def ofSmoothProperCurve {k : Type u} [Field k] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of k)) [IsIntegral C] [IsProper c]
    [SmoothOfRelativeDimension 1 c] :
    let _ : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
    CurveModel k C.functionField := by
  intro alg
  classical
  choose centre closed image using exists_closedPoint_range_stalk_eq c
  let point : Place k C.functionField → closedPoints C :=
    fun v => ⟨centre v, mem_closedPoints_iff.mpr (closed v)⟩
  have bij : Function.Bijective point := by
    constructor
    · intro v w h
      apply Place.ext
      apply ValuationSubring.toSubring_injective
      rw [← image v, ← image w, show centre v = centre w from congrArg Subtype.val h]
    · intro x
      obtain ⟨v, hv⟩ := exists_place_range_stalk_eq c x.val (mem_closedPoints_iff.mp x.property)
      exact ⟨v, Subtype.ext (eq_of_range_stalk_eq c _ _ ((image v).trans hv.symm))⟩
  let e := Equiv.ofBijective point bij
  refine ofCoordinates c (RingEquiv.refl _) (fun _ => rfl) e.symm ?_
  intro x
  obtain ⟨v, rfl⟩ := e.surjective x
  rw [e.symm_apply_apply]
  exact image v

end AlgebraicCurve.CurveModel
