/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Divisors.PointIdealSupport
public import Nyll.AlgebraicCurves.Models.Divisors.CartierModulusRestriction
public import Nyll.AlgebraicCurves.Divisors.Modulus.ClosedPointCartier
public import Nyll.SchemeTheory.Divisors.PointIdealStalk
public import Nyll.SchemeTheory.Divisors.StalkIdealExt

/-!
# The actual Cartier ideal is the product of its point ideals

The reduced ideal of each closed point has maximal-ideal stalk at that
point and unit stalk elsewhere. The product with the constructed Cartier
multiplicities therefore agrees with the original ideal at every stalk.
This identifies full ideals, including nonreduced multiplicities.
-/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K : Type u} [Field K]
  {F : Type v} [Field F] [Algebra K F] (M : CurveModel K F)

variable [IsAlgClosed K] in
/-- The point kernel is the maximal ideal in its actual curve stalk. -/
theorem pointOfClosedPoint_ker_stalkIdeal (x : closedPoints M.C) :
    (pointOfClosedPoint M.toBase x.val x.property).ker.stalkIdeal x.val =
      IsLocalRing.maximalIdeal (M.C.presheaf.stalk x.val) := by
  rw [Modulus.pointOfClosedPoint_ker_eq_closedPointIdeal M.toBase x.val x.property,
    Modulus.stalkIdeal_closedPointIdeal_self x.val x.property]

variable [IsAlgClosed K] in
/-- Away from its closed point the point kernel has unit stalk. -/
theorem pointOfClosedPoint_ker_stalkIdeal_of_ne (x : closedPoints M.C)
    (y : M.C) (hy : y ≠ x.val) :
    (pointOfClosedPoint M.toBase x.val x.property).ker.stalkIdeal y = ⊤ := by
  rw [Modulus.pointOfClosedPoint_ker_eq_closedPointIdeal M.toBase x.val x.property]
  exact Modulus.stalkIdeal_closedPointIdeal_ne x.val y x.property hy

/-- The finite point-ideal product belonging to a function-field modulus. -/
def pointIdealProduct (D : Modulus K F) : M.C.IdealSheafData :=
  ∏ w ∈ D.support, Modulus.closedPointIdeal (M.placeEquiv.symm w).val
    (M.placeEquiv.symm w).property ^ D w

/-- The ideal of a single place is its reduced closed-point ideal. -/
theorem pointIdealProduct_single_one_eq_closedPointIdeal (w : Place K F) :
    M.pointIdealProduct (Finsupp.single w 1) =
      Modulus.closedPointIdeal (M.placeEquiv.symm w).val (M.placeEquiv.symm w).property := by
  classical
  simp only [pointIdealProduct, Finsupp.support_single _ (one_ne_zero : (1 : ℕ) ≠ 0),
    Finset.prod_singleton, Finsupp.single_eq_same, pow_one]

/-- At a closed point the full product has the prescribed maximal-ideal power. -/
theorem pointIdealProduct_stalkIdeal (D : Modulus K F) (x : closedPoints M.C) :
    (M.pointIdealProduct D).stalkIdeal x.val =
      IsLocalRing.maximalIdeal (M.C.presheaf.stalk x.val) ^ D (M.placeEquiv x) := by
  classical
  rw [pointIdealProduct, Scheme.IdealSheafData.stalkIdeal_finset_prod]
  simp only [Scheme.IdealSheafData.stalkIdeal_pow]
  have he := Finset.prod_eq_single (s := D.support)
    (f := fun w => (Modulus.closedPointIdeal (M.placeEquiv.symm w).val
      (M.placeEquiv.symm w).property).stalkIdeal x.val ^ D w) (M.placeEquiv x)
  rw [he, M.placeEquiv.symm_apply_apply, Modulus.stalkIdeal_closedPointIdeal_self x.val x.property]
  · intro w _ hw
    have hne : x.val ≠ (M.placeEquiv.symm w).val := by
      intro h
      have hx : x = M.placeEquiv.symm w := Subtype.ext h
      exact hw (by rw [hx, M.placeEquiv.apply_symm_apply])
    rw [Modulus.stalkIdeal_closedPointIdeal_ne (M.placeEquiv.symm w).val x.val
        (M.placeEquiv.symm w).property hne,
      Ideal.top_pow, Ideal.one_eq_top]
  · intro hw
    rw [Finsupp.notMem_support_iff.mp hw, pow_zero]

/-- No nonclosed point lies in the support of a finite point-ideal product. -/
theorem pointIdealProduct_stalkIdeal_of_not_closed (D : Modulus K F)
    (y : M.C) (hy : ¬ IsClosed ({y} : Set M.C)) :
    (M.pointIdealProduct D).stalkIdeal y = ⊤ := by
  classical
  rw [pointIdealProduct, Scheme.IdealSheafData.stalkIdeal_finset_prod,
    ← Ideal.one_eq_top]
  apply Finset.prod_eq_one
  intro w _
  have hne : y ≠ (M.placeEquiv.symm w).val := by
    intro h
    exact hy (h.symm ▸ (M.placeEquiv.symm w).property)
  rw [Scheme.IdealSheafData.stalkIdeal_pow,
    Modulus.stalkIdeal_closedPointIdeal_ne (M.placeEquiv.symm w).val y
      (M.placeEquiv.symm w).property hne,
    Ideal.top_pow, Ideal.one_eq_top]

/-- The original Cartier ideal equals the finite product of actual point
kernel ideals with the actual Cartier multiplicities. -/
theorem eq_pointIdealProduct_cartierModulus (I : M.C.IdealSheafData)
    (hI : I.IsInvertible) : I = M.pointIdealProduct (M.cartierModulus I hI) := by
  classical
  apply Scheme.IdealSheafData.ext_of_stalkIdeal_eq
  intro y
  by_cases hy : IsClosed ({y} : Set M.C)
  · let x : closedPoints M.C := ⟨y, hy⟩
    rw [M.pointIdealProduct_stalkIdeal _ x,
      M.cartierModulus_apply, M.placeEquiv.symm_apply_apply]
    exact M.stalkIdeal_eq_maximalIdeal_pow I hI x
  · rw [M.pointIdealProduct_stalkIdeal_of_not_closed _ y hy]
    apply I.stalkIdeal_eq_top_of_notMem_support
    intro hyI
    have hyrange : y ∈ Set.range I.subschemeι := by
      rw [I.range_subschemeι]
      exact hyI
    obtain ⟨z, hz⟩ := hyrange
    exact hy (hz ▸ M.isClosed_cartierPoint I hI z)

end AlgebraicCurve.CurveModel
