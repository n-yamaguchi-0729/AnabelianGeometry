/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.SchemeTheory.FunctionFields.SectionRanges
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
import Mathlib.RingTheory.Localization.FractionRing

/-! # Regularity tested at the places of an open -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve

universe u

theorem AlgebraicCurve.range_algebraMap_functionField_eq_iInf_of_isAffineOpen
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [SmoothOfRelativeDimension 1 c]
    (U : C.Opens) (_hU : IsAffineOpen U) [Nonempty U] :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    (algebraMap Γ(C, U) C.functionField).range =
      ⨅ (v : AlgebraicCurve.Place K C.functionField)
        (_ : ∃ x : C, x ∈ U ∧ IsClosed ({x} : Set C) ∧
          (algebraMap (C.presheaf.stalk x) C.functionField).range =
            v.toValuationSubring.toSubring),
        v.toValuationSubring.toSubring := by
  intro alg
  rw [U.range_algebraMap_functionField_eq_iInf]
  ext f
  simp only [Subring.mem_iInf]
  constructor
  · rintro h _ ⟨x, mem, _, eq⟩
    exact eq ▸ h x mem
  · intro h x mem
    by_cases cl : IsClosed ({x} : Set C)
    · obtain ⟨v, eq⟩ := exists_place_range_stalk_eq c x cl
      rw [eq]
      exact h v ⟨x, mem, cl, eq⟩
    · have gen : x = genericPoint C := by
        by_contra neq
        exact cl (isClosed_singleton_of_ne_genericPoint c x neq)
      subst x
      refine ⟨f, ?_⟩
      change (C.presheaf.stalkSpecializes (specializes_refl _)).hom f = f
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      rfl

universe v

/-- A function is a section on a nonempty open exactly when it is regular at
each of the model's places lying on that open. -/
theorem AlgebraicCurve.CurveModel.mem_sectionRange_iff
    {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    (M : CurveModel K F) (U : M.C.Opens) [Nonempty U] (f : F) :
    f ∈ (M.ffEquiv.symm.toRingHom.comp (algebraMap Γ(M.C, U) M.C.functionField)).range ↔
      ∀ w : Place K F, (M.placeEquiv.symm w).val ∈ U → f ∈ w.toValuationSubring := by
  have image {A : Type u} [CommRing A] (i : A →+* M.C.functionField) :
      f ∈ (M.ffEquiv.symm.toRingHom.comp i).range ↔ M.ffEquiv f ∈ i.range := by
    rw [RingHom.mem_range, RingHom.mem_range]
    exact exists_congr fun _ => M.ffEquiv.symm_apply_eq
  have stalk (x : closedPoints M.C) :
      f ∈ (M.placeEquiv x).toValuationSubring ↔
        M.ffEquiv f ∈ (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField).range := by
    change f ∈ (M.placeOfPoint x).toValuationSubring.toSubring ↔ _
    rw [← M.range_stalk_eq x, image]
  rw [image, U.range_algebraMap_functionField_eq_iInf]
  simp only [Subring.mem_iInf]
  constructor
  · intro h w hw
    have mem := (stalk (M.placeEquiv.symm w)).mpr (h _ hw)
    rwa [M.placeEquiv.apply_symm_apply] at mem
  · intro h x hx
    by_cases closed : IsClosed ({x} : Set M.C)
    · exact (stalk ⟨x, closed⟩).mp
        (h _ (by rw [M.placeEquiv.symm_apply_apply]; exact hx))
    · have eq : x = genericPoint M.C := by
        by_contra ne
        exact closed (isClosed_singleton_of_ne_genericPoint M.toBase x ne)
      subst x
      refine ⟨M.ffEquiv f, ?_⟩
      change (M.C.presheaf.stalkSpecializes (specializes_refl _)).hom _ = _
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      rfl
