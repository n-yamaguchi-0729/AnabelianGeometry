/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Divisors.PointIdealStalk
public import Nyll.AlgebraicCurves.Models.Divisors.CartierIdealEquiv
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap

/-! # Multiplicities of the marked point products after base change -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The pullback ideal of a finite product is the product of the actual
pullback ideals. -/
theorem comap_listProd {X Y : Scheme.{u}} (I : List X.IdealSheafData) (f : Y ⟶ X) :
    I.prod.comap f = (I.map fun J => J.comap f).prod := by
  induction I with
  | nil => simp only [List.map_nil, List.prod_nil, one_eq_top, comap_top]
  | cons J I ih => simp only [List.map_cons, List.prod_cons, Stacks.IdealSheaf.comap_mul, ih]

/-- At a marked point, the product of the actual rational point ideals has
the ideal exponent given by the number of occurrences of that mark. -/
theorem pointKernelProduct_stalk_eq_pow
    {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type v} [DecidableEq ι]
    (p : ι → (Spec (.of K) ⟶ X)) [∀ i, IsClosedImmersion (p i)]
    (hp : Function.Injective (fun i => p i (IsLocalRing.closedPoint K)))
    (d : List ι) (i : ι) :
    ((d.map fun j => (p j).ker).prod).stalkIdeal (p i (IsLocalRing.closedPoint K)) =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (p i (IsLocalRing.closedPoint K))) ^
        (d.map fun j => if j = i then 1 else 0).sum := by
  let x := p i (IsLocalRing.closedPoint K)
  let m := IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  change ((d.map fun j => (p j).ker).prod).stalkIdeal x =
    m ^ (d.map fun j => if j = i then 1 else 0).sum
  have hAway (j : ι) (hj : j ≠ i) : (p j).ker.stalkIdeal x = ⊤ := by
    apply (p j).ker.stalkIdeal_eq_top_of_notMem_support
    change x ∉ ((p j).ker.support : Set X)
    rw [Scheme.Hom.support_ker, (p j).isClosedEmbedding.isClosed_range.closure_eq]
    rintro ⟨y, hy⟩
    let : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    have h := Subsingleton.elim y (IsLocalRing.closedPoint K)
    rw [h] at hy
    exact hj (hp hy)
  induction d with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_eq_top, stalkIdeal_top, List.sum_nil,
      pow_zero, Ideal.one_eq_top]
  | cons j d ih =>
    simp only [List.map_cons, List.prod_cons, stalkIdeal_mul, ih, List.sum_cons]
    by_cases hj : j = i
    · have hi : (p i).ker.stalkIdeal x = m := (p i).ker_stalkIdeal_closedPoint
      rw [ite_eq_left hj, hj, pow_add, pow_one, hi]
    · rw [ite_eq_right hj, zero_add, hAway j hj, ← Ideal.one_eq_top, one_mul]

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The actual multiplicity on a curve is the count in the corresponding
product of point ideals, including repeated occurrences of one section. -/
theorem cartierMultiplicity_pointKernelProduct
    {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F] (M : CurveModel K F)
    {ι : Type v} [DecidableEq ι]
    (p : ι → (Spec (.of K) ⟶ M.C)) [∀ i, IsClosedImmersion (p i)]
    (hp : Function.Injective (fun i => p i (IsLocalRing.closedPoint K)))
    (d : List ι) (i : ι) (x : closedPoints M.C)
    (hx : x.val = p i (IsLocalRing.closedPoint K))
    (hI : ((d.map fun j => (p j).ker).prod).IsInvertible) :
    M.cartierMultiplicity ((d.map fun j => (p j).ker).prod) hI x =
      (d.map fun j => if j = i then 1 else 0).sum := by
  let I : M.C.IdealSheafData := (d.map fun j => (p j).ker).prod
  apply M.stalk_maximalIdeal_pow_injective x
  change IsLocalRing.maximalIdeal (M.C.presheaf.stalk x.val) ^
      M.cartierMultiplicity I hI x =
    IsLocalRing.maximalIdeal (M.C.presheaf.stalk x.val) ^
      (d.map fun j => if j = i then 1 else 0).sum
  rw [← M.stalkIdeal_eq_maximalIdeal_pow I hI x]
  rw [hx]
  exact Scheme.IdealSheafData.pointKernelProduct_stalk_eq_pow p hp d i

end AlgebraicCurve.CurveModel
