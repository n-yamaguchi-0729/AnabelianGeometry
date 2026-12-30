/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Points.CompToBaseEqIdBaseClosedPointEq
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataLeIsUnit
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralAlgClosed
public import Nyll.AlgebraicCurves.Models.Charts.RangeSectionsEqMapEval2PolyPartInvPolyPart
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

import Nyll.AlgebraicCurves.Models.Charts.ProperOpenAffine

/-! # Recover an affine chart from the places on its domain -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open scoped Polynomial

namespace AnabelianGeometry.GeometricFundamentalGroup

universe u

/-- The complement of a closed point on a smooth proper curve model is affine. -/
theorem isAffineOpen_complement_closedPoint
    {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) (x : closedPoints M.C)
    (U : M.C.Opens) (hU : (U : Set M.C) = {x.val}ᶜ) : IsAffineOpen U := by
  have : Nonempty U := by
    refine ⟨⟨genericPoint M.C, ?_⟩⟩
    rw [← SetLike.mem_coe, hU, Set.mem_compl_singleton_iff]
    exact (M.closed_ne_generic x).symm
  apply isAffineOpen_of_ne_top_of_isAlgClosed M.toBase U
  intro eq
  have mem : x.val ∈ U := eq.symm ▸ TopologicalSpace.Opens.mem_top _
  rw [← SetLike.mem_coe, hU, Set.mem_compl_singleton_iff] at mem
  exact mem rfl

/-- An affine open whose regular functions agree with the image of an
injective coordinate map is the spectrum of that coordinate ring. -/
theorem affineChartOfPlaceTest {K F A : Type u} [Field K] [Field F] [Algebra K F] [CommRing A]
    (M : CurveModel K F) (U : M.C.Opens) [Nonempty U] (aff : IsAffineOpen U)
    (p : A →+* F) (inj : Function.Injective p)
    (test : ∀ g, (∀ w, (M.placeEquiv.symm w).val ∈ U → g ∈ w.toValuationSubring) ↔
      g ∈ p.range) : Nonempty (U.toScheme ≅ Spec (.of A)) := by
  let f := M.ffEquiv.symm.toRingHom.comp (algebraMap Γ(M.C, U) M.C.functionField)
  have hf : Function.Injective f :=
    M.ffEquiv.symm.injective.comp (M.C.germToFunctionField_injective U)
  have eq : f.range = p.range := Subring.ext fun g => (M.mem_sectionRange_iff U g).trans (test g)
  let left := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let right := RingEquiv.ofBijective p.rangeRestrict
    ⟨fun _ _ h => inj (congrArg Subtype.val h), p.rangeRestrict_surjective⟩
  let e := (left.trans (RingEquiv.subringCongr eq)).trans right.symm
  exact ⟨aff.isoSpec ≪≫ Scheme.Spec.mapIso e.symm.toCommRingCatIso.op⟩

open Classical in
/-- Removing the point at infinity from any proper rational curve model gives the actual
affine line as a scheme. No affine-chart or coordinate-ring isomorphism is assumed. -/
theorem nonempty_affineLine_iso_of_complement_infinity
    {K : Type u} [Field K] [IsAlgClosed K] (M : CurveModel K (RatFunc K))
    (U : M.C.Opens)
    (hU : (U : Set M.C) = {(M.placeEquiv.symm (RationalFunctionField.placeInfty K)).val}ᶜ) :
    Nonempty (U.toScheme ≅ Spec (.of K[X])) := by
  classical
  have haff : IsAffineOpen U := isAffineOpen_complement_closedPoint M _ U hU
  have inhabited : Nonempty U := by
    refine ⟨⟨(M.placeEquiv.symm (RationalFunctionField.placeOfPoint K 0)).val, ?_⟩⟩
    rw [← SetLike.mem_coe, hU, Set.mem_compl_singleton_iff]
    intro heq
    exact RationalFunctionField.placeOfPoint_ne_placeInfty K 0
      (M.placeEquiv.symm.injective (Subtype.ext heq))
  apply affineChartOfPlaceTest M U haff (algebraMap K[X] (RatFunc K))
    (RatFunc.algebraMap_injective K)
  intro g
  have inj : Function.Injective (fun w => (M.placeEquiv.symm w).val) :=
    fun _ _ h => M.placeEquiv.symm.injective (Subtype.ext h)
  simp only [← SetLike.mem_coe, hU, Set.mem_compl_singleton_iff]
  refine Iff.trans ?_ (CurveModel.polynomialCriterion g)
  exact forall_congr' fun w => imp_congr (not_congr inj.eq_iff) Iff.rfl

end AnabelianGeometry.GeometricFundamentalGroup
