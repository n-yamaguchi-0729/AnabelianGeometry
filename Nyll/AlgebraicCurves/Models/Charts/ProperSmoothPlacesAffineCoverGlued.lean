/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Construction
import Nyll.SchemeTheory.FunctionFields.PrimeDivisors.Infinity
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AlgebraicCurves.Models.FunctionFields.FieldReparametrization
public import Nyll.AlgebraicCurves.Models.Charts.IsAffineOpenMemFinsetField

/-! # Proper smooth models from a separating parameter and its reciprocal -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry IntermediateField TopologicalSpace
open scoped IntermediateField.algebraAdjoinAdjoin

universe u

namespace AlgebraicCurve.CurveModel

theorem proper_smooth_of_separatingParameter
    (K : Type u) [Field K] [PerfectField K] {L : Type u} [Field L] [Algebra K L]
    (t : L) [Fact (t ≠ 0)] (ht : Transcendental K t)
    [FiniteDimensional K⟮t⟯ L] [Algebra.IsSeparable K⟮t⟯ L] :
    IsProper (gluedToBase K t) ∧ SmoothOfRelativeDimension 1 (gluedToBase K t) := by
  have inv :=
    FieldArithmetic.Chapter06.PrimeDivisorsAtInfinity.intermediateField_adjoin_inv_eq_adjoin ht
  have : FiniteDimensional K⟮t⁻¹⟯ L := by
    rw [inv]
    infer_instance
  have : Algebra.IsSeparable K⟮t⁻¹⟯ L := by
    rw [inv]
    infer_instance
  exact ⟨proper_of_finite_charts K t,
    smoothOfRelativeDimension_one_gluedToBase_of_charts K t (smooth_chart_of_normal K t ht)
      (smooth_chart_of_normal K t⁻¹ (fun h => ht (IsAlgebraic.inv_iff.mp h)))⟩

/-- Keep the two-chart scheme and recover its places from the centres of the
valuation rings on this smooth proper curve. -/
def ofSeparatingParameter
    (K : Type u) [Field K] [PerfectField K] {L : Type u} [Field L] [Algebra K L]
    (t : L) [Fact (t ≠ 0)] (ht : Transcendental K t)
    [FiniteDimensional K⟮t⟯ L] [Algebra.IsSeparable K⟮t⟯ L] : CurveModel K L := by
  have : IsProper (gluedToBase K t) := (proper_smooth_of_separatingParameter K t ht).1
  have : SmoothOfRelativeDimension 1 (gluedToBase K t) :=
    (proper_smooth_of_separatingParameter K t ht).2
  let : Algebra K (glued K t).functionField :=
    (baseToFunctionField (gluedToBase K t)).toAlgebra
  let e : L ≃ₐ[K] (glued K t).functionField :=
    AlgEquiv.ofCommutes (e := gluedFunctionFieldEquiv K t)
      (gluedFunctionFieldEquiv_algebraMap K t)
  exact (ofSmoothProperCurve (gluedToBase K t)).reparametrizeField e.symm

theorem isProper_smooth_places_affineCover_glued (K : Type u)
  [Field K]
    [PerfectField K] {L : Type u} [Field L] [Algebra K L] (t : L) [Fact (t ≠ 0)]
    (ht : Transcendental K t) [FiniteDimensional ↥K⟮t⟯ L] [Algebra.IsSeparable ↥K⟮t⟯ L] :
    IsProper (gluedToBase K t) ∧
    SmoothOfRelativeDimension 1 (gluedToBase K t) ∧
    (∃ P : closedPoints (glued K t) → Place K L, Function.Bijective P ∧
      ∀ x : closedPoints (glued K t),
        (((gluedFunctionFieldEquiv K t).symm : (glued K t).functionField ≃+* L).toRingHom.comp
            (algebraMap ((glued K t).presheaf.stalk x.val) (glued K t).functionField)).range =
          (P x).toValuationSubring.toSubring) ∧
    (∀ F : Finset (glued K t), ∃ U : (glued K t).Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) := by
  let M := ofSeparatingParameter K t ht
  exact ⟨M.isProper, M.smooth,
    ⟨M.placeOfPoint, M.placeOfPoint_bijective, M.range_stalk_eq⟩, M.finset_subset_affineOpen⟩

end AlgebraicCurve.CurveModel

end
