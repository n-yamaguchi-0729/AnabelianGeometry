/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Fibre
public import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import StacksFrontier.AlgebraicGeometry.Groupoids.GroupSchemeProperties.Dimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal

/-! # Uniform dimension of smooth groups over local bases -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace GoodReductionJacobian.RelativeGroupLaw

private theorem dimAt_eq_fibreDim {R : Type u} [CommRing R] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of R)} [LocallyOfFiniteType f] (G : RelativeGroupLaw R f) (x : X) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
      topologicalKrullDim (f.fiber (f x)) := by
  let k := baseResidueField (f x)
  let F := f.fiber (f x)
  let : F.Over (Spec (.of k)) := ⟨fibreStr f (f x)⟩
  let : GrpObj (F.asOver (Spec (.of k))) := (G.fibre (f x)).grpObjOverMk
  have : LocallyOfFiniteType (F ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback f (basePointInclusion (f x))) inferInstance
  exact (topologicalKrullDim_eq_topologicalKrullDimAt_of_groupScheme k F (f.asFiber x)).symm

/-- On a group fibre all local dimensions agree with the dimension at the unit.
The unit section takes its values over generalizations of the closed point. -/
theorem exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
      [Smooth f]
    (G : RelativeGroupLaw R f) :
    ∃ d : ℕ, SmoothOfRelativeDimension d f := by
  let e := G.one (𝟙 (Spec (.of R)))
  let cm := isCohenMacaulay_fiber_of_smooth f
  let d := relativeDimensionFunction f cm
  refine ⟨d (e.val (IsLocalRing.closedPoint R)),
    Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq f _ fun x => ?_⟩
  have h : f (e.val (f x)) = f x := by
    exact congrArg (fun u : Spec (.of R) ⟶ Spec (.of R) => u (f x)) e.property
  have hd : d (e.val (f x)) = d (e.val (IsLocalRing.closedPoint R)) :=
    (((IsLocalRing.specializes_closedPoint (f x)).map e.val.continuous).map d.continuous).eq
  rw [dimAt_eq_fibreDim G x,
    ← congrArg (fun s => topologicalKrullDim (f.fiber s)) h,
    ← dimAt_eq_fibreDim G (e.val (f x)), relativeDimensionFunction_apply f cm]
  exact congrArg (fun n : ℕ => (n : WithBot ℕ∞)) hd

end GoodReductionJacobian.RelativeGroupLaw
