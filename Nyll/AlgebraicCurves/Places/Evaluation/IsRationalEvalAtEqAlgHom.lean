/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.Places.Degree.IsRationalAlgClosed
import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

import Nyll.AlgebraicCurves.FunctionFields.Constants.MemRangeAlgebraMapIsAlgebraic
import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparableRationalCoordinate
import Nyll.AlgebraicCurves.Places.Evaluation.EvalAtMapEqComapEq

/-! # Realizing a character of a subalgebra at a place -/

public section

namespace AlgebraicCurve

/-- A character with a nonconstant argument is realized by evaluation. The
rational coordinate need not lie in the subalgebra, and the base need not be closed. -/
theorem exists_place_realizing_character {K F : Type*} [Field K] [Field F] [Algebra K F]
    (t : F) [FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F]
    (S : Subalgebra K F) (χ : S →ₐ[K] K) (z : S) (hz : (z : F) ≠ algebraMap K F (χ z)) :
    ∃ v : Place K F, ∀ f : S, (f : F) ∈ v.toValuationSubring ∧ v.evalAt (f : F) = χ f := by
  obtain ⟨V, contains, centered⟩ := Ideal.image_subset_nonunits_valuationSubring
    (K := F) (A := S.toSubring) (RingHom.ker χ.toRingHom) (RingHom.ker_ne_top χ.toRingHom)
  have difference (f : S) : (f : F) - algebraMap K F (χ f) ∈ V.nonunits := by
    refine centered ⟨f - algebraMap K S (χ f), ?_, rfl⟩
    change χ (f - algebraMap K S (χ f)) = 0
    rw [map_sub, χ.commutes]
    exact sub_self _
  have proper := V.ne_top_of_mem_nonunits (difference z) (sub_ne_zero.mpr hz)
  obtain ⟨v, eq, _⟩ := (Place.uniquePlace_iff_proper t V
    (fun a => contains (S.algebraMap_mem a))).mpr proper
  refine ⟨v, fun f => ⟨?_, v.evalAt_eq_of_sub_mem_nonunits ?_⟩⟩
  · rw [eq]
    exact contains f.property
  · rw [eq]
    exact difference f

end AlgebraicCurve

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Exists_place_isRational_forall_evalAt_eq_of_algHom
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward
  AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward
  AlgebraicCurve.Place.instIsLocalHomRestrictInclusion
  AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
  AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

open AlgebraicCurve IsLocalRing

namespace EvalPlaceSol

theorem transcendental_of_forall_ne {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : ∀ c : K, x ≠ algebraMap K F c) : Transcendental K x := by
  intro algebraic
  obtain ⟨c, hc⟩ := AlgebraicCurve.mem_range_algebraMap_of_isAlgebraic algebraic
  exact hx c hc.symm

theorem isRational_of_transcendental {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional ↥(IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) : v.IsRational := by
  obtain ⟨_, _, _, _⟩ :=
    AlgebraicCurve.FunctionField.exists_finite_ratFunc_algebra_with_X_eq hx inferInstance
  exact v.isRational_of_isAlgClosed

end EvalPlaceSol

open EvalPlaceSol in
theorem _root_.AlgebraicCurve.exists_place_isRational_forall_evalAt_eq_of_algHom
    (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (x : F)
    [FiniteDimensional ↥(IntermediateField.adjoin K ({x} : Set F)) F]
    (hx : ∀ c : K, x ≠ algebraMap K F c)
    (S : Subalgebra K F) (hxS : x ∈ S)
    (_hS : ∀ f ∈ S, ∀ w : Place K F, w.IsRational → x ∈ w.toValuationSubring → f ∈
      w.toValuationSubring)
    (χ : ↥S →ₐ[K] K) :
    ∃ r : Place K F, r.IsRational ∧ x ∈ r.toValuationSubring ∧
      ∀ f : ↥S, (f : F) ∈ r.toValuationSubring ∧ r.evalAt (f : F) = χ f := by
  let z : S := ⟨x, hxS⟩
  obtain ⟨v, values⟩ := AlgebraicCurve.exists_place_realizing_character x S χ z (hx (χ z))
  exact ⟨v, isRational_of_transcendental x (transcendental_of_forall_ne x hx) v,
    (values z).1, values⟩

end AlgebraicCurves.Places.Proofs.Exists_place_isRational_forall_evalAt_eq_of_algHom
end ProofImplementation
