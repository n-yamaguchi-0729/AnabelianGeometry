/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq
public import Nyll.AlgebraicCurves.Models.LocalGeometry.EqRangeStalkEq
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseDegEqOne
public import Nyll.AlgebraicCurves.Places.NotMemNeMem

/-! # Detecting poles by the centres of places -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicCurve

variable {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (.of K))
  [IsIntegral C] [SmoothOfRelativeDimension 1 c]

/-- It suffices to test regularity against the places centred at the point.
At the generic point the stalk itself is the entire function field. -/
theorem regular_iff_all_centred_places (x : C) (f : C.functionField) :
    let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
    f ∈ (algebraMap (C.presheaf.stalk x) C.functionField).range ↔
      ∀ v : Place K C.functionField,
        (algebraMap (C.presheaf.stalk x) C.functionField).range =
          v.toValuationSubring.toSubring → f ∈ v.toValuationSubring := by
  intro A
  constructor
  · intro h v hv
    rw [hv] at h
    exact h
  · intro h
    rcases eq_or_ne x (genericPoint C) with rfl | ne
    · exact ⟨f, ConcreteCategory.congr_hom (C.presheaf.stalkSpecializes_refl (genericPoint C)) f⟩
    obtain ⟨v, hv⟩ := exists_place_range_stalk_eq c x (isClosed_singleton_of_ne_genericPoint c x ne)
    rw [hv]
    exact h v hv

theorem exists_transcendental_mem_range_stalk_iff_ne
    {K : Type u} [Field K] [IsAlgClosed K] {C : Scheme.{u}} (c : C ⟶ Spec (.of K))
    [IsIntegral C] [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (Q : C) (hQ : IsClosed ({Q} : Set C)) :
    let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
    ∃ f : C.functionField, Transcendental K f ∧
      ∀ x : C, f ∈ (algebraMap (C.presheaf.stalk x) C.functionField).range ↔ x ≠ Q := by
  intro A
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : Algebra.EssFiniteType K C.functionField := essFiniteType_functionField c
  have : IsCurveOver K C.functionField :=
    isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
      c (RingEquiv.refl _) (fun _ => rfl)
  obtain ⟨v, centre⟩ := exists_place_range_stalk_eq c Q hQ
  have : Module.Finite K v.ResidueField := IsCurveOver.finite_residueField v
  obtain ⟨f, pole, away⟩ := Place.exists_not_mem_and_forall_ne_mem
    (constantsAreBase_of_residueEquiv v v.residueConstants) v
  refine ⟨f, fun h => pole (v.mem_toValuationSubring_of_isIntegral h.isIntegral.tower_top), ?_⟩
  intro x
  have regular := regular_iff_all_centred_places c x f
  dsimp only at regular
  rw [regular]
  constructor
  · rintro test rfl
    exact pole (test v centre)
  · intro ne w hw
    apply away w
    rintro rfl
    exact ne (eq_of_range_stalk_eq c x Q (hw.trans centre.symm))

end AlgebraicCurve
