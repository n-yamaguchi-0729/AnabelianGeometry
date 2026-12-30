/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Models.LocalGeometry.ClosedPointRangeStalkEq
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq
public import Nyll.AlgebraicCurves.Models.LocalGeometry.EqRangeStalkEq
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Topology.JacobsonSpace

/-!
# A two-open cover on places

The complement of any proper open has a closed point by the Jacobson property.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace AlgebraicCurves.Places.Proofs.PlacesOf_union_eq_univ_of_sup_eq_top

namespace AlgebraicCurve

variable {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (.of K)) [IsIntegral C]

theorem placesOf_top [IsProper c] [SmoothOfRelativeDimension 1 c] :
    let := (baseToFunctionField c).toAlgebra
    placesOf c (⊤ : C.Opens) = Set.univ := by
  intro base
  apply Set.univ_subset_iff.mp
  intro v _
  rw [mem_placesOf_iff]
  exact (exists_closedPoint_range_stalk_eq c v).imp fun _ hx => ⟨trivial, hx⟩

theorem exists_not_mem_placesOf [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U : C.Opens) (hU : U ≠ ⊤) :
    let := (baseToFunctionField c).toAlgebra
    ∃ v : Place K C.functionField, v ∉ placesOf c U := by
  intro base
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace c
  have outside : ((U : Set C)ᶜ).Nonempty :=
    Set.nonempty_compl.mpr fun eq => hU (TopologicalSpace.Opens.ext eq)
  obtain ⟨z, hz, closed⟩ :=
    nonempty_inter_closedPoints outside U.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨w, hw⟩ := exists_place_range_stalk_eq c z (mem_closedPoints_iff.mp closed)
  refine ⟨w, ?_⟩
  rintro ⟨y, inside, _, hy⟩
  exact hz ((eq_of_range_stalk_eq c y z (hy.trans hw.symm)) ▸ inside)

theorem placesOf_union_eq_univ_of_sup_eq_top' [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U V : C.Opens) (hUV : U ⊔ V = ⊤) (hU : U ≠ ⊤) (hV : V ≠ ⊤) :
    let := (baseToFunctionField c).toAlgebra
    placesOf c U ∪ placesOf c V = Set.univ ∧
      (∃ v : Place K C.functionField, v ∉ placesOf c U) ∧
      (∃ v : Place K C.functionField, v ∉ placesOf c V) := by
  intro base
  refine ⟨?_, exists_not_mem_placesOf c U hU,
    exists_not_mem_placesOf c V hV⟩
  refine (placesOf_sup c U V).symm.trans ?_
  rw [hUV]
  exact placesOf_top c

end AlgebraicCurve

open _root_.AlgebraicCurve
  _root_.AlgebraicCurves.Places.Proofs.PlacesOf_union_eq_univ_of_sup_eq_top.AlgebraicCurve in
theorem _root_.AlgebraicCurve.placesOf_union_eq_univ_of_sup_eq_top {K : Type u} [Field K] {C :
  Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U V : C.Opens) (hUV : U ⊔ V = ⊤) (hU : U ≠ ⊤) (hV : V ≠ ⊤) :
    letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    AlgebraicCurve.placesOf c U ∪ AlgebraicCurve.placesOf c V = Set.univ ∧
      (∃ v : AlgebraicCurve.Place K C.functionField, v ∉ AlgebraicCurve.placesOf c U) ∧
      (∃ v : AlgebraicCurve.Place K C.functionField, v ∉ AlgebraicCurve.placesOf c V) :=
  placesOf_union_eq_univ_of_sup_eq_top' c U V hUV hU hV
end AlgebraicCurves.Places.Proofs.PlacesOf_union_eq_univ_of_sup_eq_top
