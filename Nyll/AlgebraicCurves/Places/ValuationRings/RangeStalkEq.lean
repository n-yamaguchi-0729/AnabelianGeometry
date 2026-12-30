/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionDVRStalkIsClosed
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

import Nyll.SchemeTheory.FunctionFields.PrimeDivisors.Basic

/-!
# Exists place range stalk eq

A closed-point local ring of a smooth integral curve determines a place with the same image in the
function field.
-/

@[expose] public section

section ProofImplementation

open _root_.CategoryTheory
open _root_.AlgebraicGeometry
open _root_.AlgebraicCurve

universe u

open scoped AlgebraicCurve

namespace AlgebraicCurve

theorem baseToFunctionField_apply_eq_algebraMap_stalk
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K)) [IsIntegral C]
    (x : C) (a : K) :
    baseToFunctionField c a =
      algebraMap (C.presheaf.stalk x) C.functionField
        ((C.presheaf.germ ⊤ x trivial).hom (c.appTop.hom ((Scheme.ΓSpecIso
          (CommRingCat.of K)).inv.hom a))) := by
  exact (TopCat.Presheaf.germ_stalkSpecializes_apply C.presheaf
    (U := ⊤) (y := x) (x := genericPoint C) trivial (genericPoint_specializes x)
    (c.affineCoefficients.hom a)).symm

end AlgebraicCurve

namespace AlgebraicCurves.Places.Proofs.Exists_place_range_stalk_eq

theorem _root_.AlgebraicCurve.exists_place_range_stalk_eq
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [SmoothOfRelativeDimension 1 c]
    (x : C) (hx : IsClosed ({x} : Set C)) :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∃ v : AlgebraicCurve.Place K C.functionField,
      (algebraMap (C.presheaf.stalk x) C.functionField).range = v.toValuationSubring.toSubring := by
  intro coeff
  have : IsDiscreteValuationRing (C.presheaf.stalk x) :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
  let V := ((IsDiscreteValuationRing.maximalIdeal (C.presheaf.stalk x)).valuation
    C.functionField).valuationSubring
  let e : C.presheaf.stalk x ≃+* V :=
    IsDiscreteValuationRing.equivValuationSubring (A := C.presheaf.stalk x) (K := C.functionField)
  have : IsDiscreteValuationRing V :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  have range : (algebraMap (C.presheaf.stalk x) C.functionField).range = V.toSubring := by
    apply SetLike.ext
    intro z
    constructor
    · rintro ⟨a, rfl⟩
      exact (e a).property
    · intro hz
      exact ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)⟩
  have constants (a : K) : algebraMap K C.functionField a ∈ V := by
    change baseToFunctionField c a ∈ V.toSubring
    rw [← range]
    exact ⟨_, (baseToFunctionField_apply_eq_algebraMap_stalk c x a).symm⟩
  let v : FieldArithmetic.Chapter06.DiscreteKValuation K C.functionField :=
    ⟨V, inferInstance, constants⟩
  exact ⟨⟨V, constants, v.valuationSubring_ne_top, inferInstance⟩, range⟩

end AlgebraicCurves.Places.Proofs.Exists_place_range_stalk_eq
end ProofImplementation
