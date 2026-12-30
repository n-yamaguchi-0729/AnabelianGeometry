/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Divisors.CartierIdealEquiv

import Nyll.AlgebraicCurves.Models.Points.CompToBaseEqIdBaseClosedPointEq

/-! # Cartier multiplicities of actual point sums -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K : Type u} [Field K]
  {F : Type v} [Field F] [Algebra K F] (M : CurveModel K F)

/-- The simple closed-point subscheme has rank equal to its place degree over
the original field, including points with nontrivial residue extension. -/
theorem closedPointIdeal_finite_and_finrank (x : closedPoints M.C) :
    let g := (Modulus.closedPointIdeal x.val x.property).subschemeι ≫ M.toBase
    IsFinite g ∧ ∀ t : Spec (.of K), g.finrank t = (M.placeOfPoint x).deg := by
  let : Algebra K (M.C.residueField x.val) := (Modulus.residueBase M.toBase x.val).toAlgebra
  let r := M.residuePlaceEquiv x
  obtain ⟨hfinite, hdeg⟩ := Modulus.closedPointIdeal_finite_and_finrank M.toBase x.val x.property
  exact ⟨hfinite, fun t => (hdeg t).trans r.toLinearEquiv.finrank_eq⟩

variable [IsAlgClosed K]

/-- The point product of a simple place is the actual kernel ideal of its point. -/
theorem pointIdealProduct_single_one (w : Place K F) :
    M.pointIdealProduct (Finsupp.single w 1) =
      (pointOfClosedPoint M.toBase (M.placeEquiv.symm w).val
        (M.placeEquiv.symm w).property).ker := by
  rw [M.pointIdealProduct_single_one_eq_closedPointIdeal,
    Modulus.pointOfClosedPoint_ker_eq_closedPointIdeal M.toBase
      (M.placeEquiv.symm w).val (M.placeEquiv.symm w).property]

/-- The full Cartier divisor of a point ideal is its place with multiplicity one. -/
theorem cartierModulus_closedPoint (x : closedPoints M.C) :
    M.cartierModulus (pointOfClosedPoint M.toBase x.val x.property).ker
      (Scheme.Hom.isInvertible_ker_of_comp_eq_id _
        (pointOfClosedPoint_comp M.toBase x.val x.property)) =
        Finsupp.single (M.placeEquiv x) 1 := by
  have h := M.cartierModulus_pointIdealProduct (Finsupp.single (M.placeEquiv x) 1)
  simpa only [M.pointIdealProduct_single_one, M.placeEquiv.symm_apply_apply] using h

/-- The same divisor formula for an arbitrary actual rational point. -/
theorem cartierModulus_point
    (p : {p : Spec (CommRingCat.of K) ⟶ M.C // p ≫ M.toBase = 𝟙 _}) :
    M.cartierModulus p.val.ker (Scheme.Hom.isInvertible_ker_of_comp_eq_id _ p.property) =
      Finsupp.single (M.pointEquivPlace p) 1 := by
  let x := pointEquivClosedPoint M.toBase p
  have hp : pointOfClosedPoint M.toBase x.val x.property = p.val :=
    congrArg Subtype.val ((pointEquivClosedPoint M.toBase).symm_apply_apply p)
  have h := M.cartierModulus_closedPoint x
  have hp' : (⟨(pointOfClosedPoint M.toBase x.val x.property).ker,
      Scheme.Hom.isInvertible_ker_of_comp_eq_id _
        (pointOfClosedPoint_comp M.toBase x.val x.property)⟩ :
      {I : M.C.IdealSheafData // I.IsInvertible}) =
        ⟨p.val.ker, Scheme.Hom.isInvertible_ker_of_comp_eq_id _ p.property⟩ :=
    Subtype.ext (congrArg Scheme.Hom.ker hp)
  exact (congrArg M.cartierIdealEquiv hp').symm.trans h

omit [IsAlgClosed K] in
/-- A finite product of invertible ideal sheaves is invertible. -/
theorem invertible_product {ι : Type*} (s : Finset ι)
    (I : ι → M.C.IdealSheafData) (hI : ∀ i, (I i).IsInvertible) :
    (∏ i ∈ s, I i).IsInvertible := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top]
    exact Scheme.IdealSheafData.isInvertible_top
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hI a).mul ih

omit [IsAlgClosed K] in
/-- Cartier multiplicities of a finite ideal product are the sum of multiplicities. -/
theorem cartierModulus_finset_prod {ι : Type*} (s : Finset ι)
    (I : ι → M.C.IdealSheafData) (hI : ∀ i, (I i).IsInvertible) :
    M.cartierModulus (∏ i ∈ s, I i) (invertible_product M s I hI) =
      ∑ i ∈ s, M.cartierModulus (I i) (hI i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := M.cartierModulus_pointIdealProduct 0
    simpa only [pointIdealProduct, Finsupp.support_zero, Finset.prod_empty,
      Finset.sum_empty] using h
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [M.cartierModulus_mul (I a) (∏ i ∈ s, I i) (hI a)
      (invertible_product M s I hI), ih]

/-- A finite family of actual point kernels retains exactly its multiplicity sum. -/
theorem cartierModulus_point_prod {ι : Type*} (s : Finset ι)
    (p : ι → {p : Spec (CommRingCat.of K) ⟶ M.C // p ≫ M.toBase = 𝟙 _}) :
    M.cartierModulus (∏ i ∈ s, (p i).val.ker)
        (invertible_product M s _ (fun i =>
          Scheme.Hom.isInvertible_ker_of_comp_eq_id _ (p i).property)) =
      ∑ i ∈ s, Finsupp.single (M.pointEquivPlace (p i)) 1 := by
  rw [M.cartierModulus_finset_prod s (fun i => (p i).val.ker)
    (fun i => Scheme.Hom.isInvertible_ker_of_comp_eq_id _ (p i).property)]
  apply Finset.sum_congr rfl
  intro i hi
  exact M.cartierModulus_point (p i)

end AlgebraicCurve.CurveModel
