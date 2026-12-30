/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.ValuationRingStalkSmoothOfRelativeDimensionOne
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq

/-! # Finding a centre on a smooth proper curve -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicCurve

private theorem centreOfInclusion {K : Type u} [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of K)) [IsIntegral C] [SmoothOfRelativeDimension 1 c] :
    let _ := (baseToFunctionField c).toAlgebra
    ∀ (v : Place K C.functionField) (x : C),
      (algebraMap (C.presheaf.stalk x) C.functionField).range ≤ v.toValuationSubring.toSubring →
      IsClosed ({x} : Set C) ∧
        (algebraMap (C.presheaf.stalk x) C.functionField).range =
          v.toValuationSubring.toSubring := by
  intro coeff v x incl
  have closed : IsClosed ({x} : Set C) := by
    apply isClosed_singleton_of_ne_genericPoint c x
    rintro rfl
    apply v.ne_top'
    apply top_unique
    intro a _
    refine incl ⟨a, ?_⟩
    change (C.presheaf.stalkSpecializes (specializes_refl _)).hom a = a
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  obtain ⟨w, hw⟩ := exists_place_range_stalk_eq c x closed
  rw [hw] at incl
  exact ⟨closed, hw.trans (congrArg (fun z : Place K C.functionField =>
    z.toValuationSubring.toSubring) (Place.eq_of_toValuationSubring_le (v := w) (w := v) incl))⟩

theorem exists_closedPoint_range_stalk_eq
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c] :
    let _ := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∀ v : AlgebraicCurve.Place K C.functionField, ∃ x : C, IsClosed ({x} : Set C) ∧
      (algebraMap (C.presheaf.stalk x) C.functionField).range = v.toValuationSubring.toSubring := by
  intro coeff v
  let R := v.toValuationSubring
  let i := CommRingCat.ofHom (algebraMap R C.functionField)
  let b := CommRingCat.ofHom ((baseToFunctionField c).codRestrict R v.algebraMap_mem')
  have sq : C.fromSpecStalk (genericPoint C) ≫ c = Spec.map i ≫ Spec.map b := by
    rw [fromSpecStalk_genericPoint_comp_base, ← Spec.map_comp]
    rfl
  have proper : IsProper c := inferInstance
  rw [IsProper.eq_valuativeCriterion] at proper
  have criterion : ValuativeCriterion c := proper.1.1.1
  obtain ⟨g, hg, -⟩ := (criterion.existence
    ⟨R, C.functionField, C.fromSpecStalk (genericPoint C), Spec.map b, ⟨sq⟩⟩).exists_lift
  change Spec.map i ≫ g = C.fromSpecStalk (genericPoint C) at hg
  let x := g (IsLocalRing.closedPoint R)
  have factor : Scheme.stalkClosedPointTo g ≫ i =
      C.presheaf.stalkSpecializes (genericPoint_specializes x) := by
    apply Spec.map_injective
    apply (cancel_mono (C.fromSpecStalk x)).mp
    rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk,
      hg, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  refine ⟨x, centreOfInclusion c v x ?_⟩
  rintro _ ⟨a, rfl⟩
  have value := congrArg (fun m => m.hom a) factor
  change (C.presheaf.stalkSpecializes (genericPoint_specializes x)).hom a ∈ R
  rw [← value]
  exact ((Scheme.stalkClosedPointTo g).hom a).property

end AlgebraicCurve
