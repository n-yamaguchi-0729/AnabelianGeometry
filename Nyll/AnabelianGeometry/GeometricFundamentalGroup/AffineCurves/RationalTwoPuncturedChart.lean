/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.AffineCurves.RationalPuncturedChart
public import Nyll.AlgebraicCurves.Models.Charts.RangeSectionsEqMapEval2PolyPartInvPolyPart
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Algebra.Ring.Subring.Basic

import Nyll.AlgebraicCurves.Models.Charts.ProperOpenAffine

/-! # Laurent coordinates on the complement of zero and infinity -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace AnabelianGeometry.GeometricFundamentalGroup

universe u

open Classical in
/-- The complement of zero and infinity in a proper rational curve model is the spectrum of
the Laurent polynomial ring. The section-ring comparison and affineness are constructed. -/
theorem nonempty_laurent_iso_of_complement_zero_infinity
    {K : Type u} [Field K] [IsAlgClosed K] (M : CurveModel K (RatFunc K))
    (U : M.C.Opens)
    (hU : (U : Set M.C) =
      {(M.placeEquiv.symm (RationalFunctionField.placeInfty K)).val,
        (M.placeEquiv.symm (RationalFunctionField.placeOfPoint K 0)).val}ᶜ) :
    Nonempty (U.toScheme ≅ Spec (.of (LaurentPolynomial K))) := by
  classical
  have inhabited : Nonempty U := by
    refine ⟨⟨(M.placeEquiv.symm (RationalFunctionField.placeOfPoint K 1)).val, ?_⟩⟩
    rw [← SetLike.mem_coe, hU]
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · intro heq
      exact RationalFunctionField.placeOfPoint_ne_placeInfty K 1
        (M.placeEquiv.symm.injective (Subtype.ext heq))
    · intro heq
      exact one_ne_zero (RationalFunctionField.placeOfPoint_injective K
        (M.placeEquiv.symm.injective (Subtype.ext heq)))
  have aff : IsAffineOpen U := by
    apply isAffineOpen_of_ne_top_of_isAlgClosed M.toBase U
    intro eq
    let p := M.placeEquiv.symm (RationalFunctionField.placeInfty K)
    have mem : p.val ∈ U := eq.symm ▸ TopologicalSpace.Opens.mem_top _
    rw [← SetLike.mem_coe, hU, Set.mem_compl_iff] at mem
    exact mem (Set.mem_insert _ _)
  apply affineChartOfPlaceTest M U aff CurveModel.readLaurent CurveModel.readLaurent_injective
  intro g
  simp only [← SetLike.mem_coe, hU, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Subtype.val_inj, M.placeEquiv.symm.injective.eq_iff, not_or]
  exact CurveModel.overlapCriterion g

end AnabelianGeometry.GeometricFundamentalGroup
