/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.SchemeTheory.FunctionFields.RatFuncAlgEquivApplyXEqMoebius
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncDegreeEqZeroEqOrdAlgebraMap
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic

import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
import Nyll.AlgebraicCurves.Places.RingEquiv

/-! # A rational coordinate with prescribed pole and zero -/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Rational.Proofs
namespace RationalFunctionField_exists_algEquiv_congrRingEquiv_placeInfty_eq_placeOfPoint_zero_eq
open AlgebraicCurve

namespace LMOB
open AlgebraicCurve.RationalFunctionField

variable {K : Type*} [Field K]

theorem ord_congr_symm (ψ : RatFunc K ≃ₐ[K] RatFunc K) (u : Place K (RatFunc K)) (g : RatFunc K) :
    (Place.congrRingEquiv ψ.symm.toRingEquiv (fun a => ψ.symm.commutes a) u).ord g =
      u.ord (ψ g) := by
  calc
    (Place.congrRingEquiv ψ.symm.toRingEquiv (fun a => ψ.symm.commutes a) u).ord g =
        (Place.congrRingEquiv ψ.symm.toRingEquiv (fun a => ψ.symm.commutes a) u).ord
          (ψ.symm (ψ g)) := by rw [ψ.symm_apply_apply]
    _ = _ := Place.ord_congrRingEquiv ψ.symm.toRingEquiv (fun a => ψ.symm.commutes a) u (ψ g)

theorem algebraMap_X_sub_C (b : K) :
    algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C b) = RatFunc.X - RatFunc.C b
      := by
  exact (map_sub (algebraMap (Polynomial K) (RatFunc K)) Polynomial.X (Polynomial.C b)).trans
    (congrArg₂ (· - ·) RatFunc.algebraMap_X (RatFunc.algebraMap_C b))

theorem X_sub_C_ne_zero (b : K) : (RatFunc.X - RatFunc.C b : RatFunc K) ≠ 0 := by
  rw [← algebraMap_X_sub_C]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero b)

theorem ord_placeOfPoint_X_sub_C_self (b : K) : (placeOfPoint K b).ord (RatFunc.X - RatFunc.C b) =
  1 := by
  rw [← algebraMap_X_sub_C, ord_placeOfPoint_algebraMap b (Polynomial.X_sub_C_ne_zero b),
    Polynomial.rootMultiplicity_X_sub_C_self, Nat.cast_one]

theorem ord_placeOfPoint_zero_X : (placeOfPoint K (0 : K)).ord (RatFunc.X : RatFunc K) = 1 := by
  simpa only [map_zero, sub_zero] using ord_placeOfPoint_X_sub_C_self (0 : K)

variable [DecidableEq (RatFunc K)]

theorem ord_placeInfty_X_sub_C (b : K) : (placeInfty K).ord (RatFunc.X - RatFunc.C b) = -1 := by
  rw [← algebraMap_X_sub_C, ord_placeInfty_algebraMap (Polynomial.X_sub_C_ne_zero b),
    Polynomial.natDegree_X_sub_C, Nat.cast_one]

theorem ord_X_sub_C' (b : K) (v : Place K (RatFunc K)) :
    v.ord (RatFunc.X - RatFunc.C b) =
      (Finsupp.single (placeOfPoint K b) (1 : ℤ) + Finsupp.single (placeInfty K) (-1 : ℤ)) v := by
  exact (congrArg v.ord (algebraMap_X_sub_C b).symm).trans (ord_X_sub_C K b v)

omit [DecidableEq (RatFunc K)] in
theorem eq_placeOfPoint_of_ord_pos (u : Place K (RatFunc K)) (b : K)
    (hu : 0 < u.ord (RatFunc.X - RatFunc.C b)) : u = placeOfPoint K b := by
  classical
  by_cases h : u = placeInfty K
  · rw [h, ord_placeInfty_X_sub_C] at hu
    omega
  rw [ord_X_sub_C', add_apply, Finsupp.single_eq_of_ne h, add_zero] at hu
  by_contra ne
  rw [Finsupp.single_eq_of_ne ne] at hu
  exact lt_irrefl _ hu

omit [DecidableEq (RatFunc K)] in
theorem ord_placeOfPoint_X_sub_C_of_ne {b b' : K} (hb : b ≠ b') :
    (placeOfPoint K b').ord (RatFunc.X - RatFunc.C b) = 0 := by
  classical
  have nonneg := (placeOfPoint K b').ord_nonneg_of_mem
    (algebraMap_polynomial_mem_of_ne_placeInfty K (placeOfPoint_ne_placeInfty K b')
      (Polynomial.X - Polynomial.C b))
  rw [algebraMap_X_sub_C] at nonneg
  exact le_antisymm (le_of_not_gt fun pos =>
    hb ((placeOfPoint_injective K (eq_placeOfPoint_of_ord_pos _ b pos)).symm)) nonneg

/-- Use the ratio of the two linear factors, omitting the factor for infinity. -/
private theorem coordinate (v w : Place K (RatFunc K)) (hne : v ≠ w)
    (hv : v = placeInfty K ∨ ∃ c, v = placeOfPoint K c)
    (hw : w = placeInfty K ∨ ∃ d, w = placeOfPoint K d) :
    ∃ φ : RatFunc K ≃ₐ[K] RatFunc K, v.ord (φ RatFunc.X) = -1 ∧ w.ord (φ RatFunc.X) = 1 := by
  rcases hv with rfl | ⟨c, rfl⟩ <;> rcases hw with rfl | ⟨d, rfl⟩
  · exact (hne rfl).elim
  · obtain ⟨φ, hφ⟩ := RatFunc.exists_algEquiv_apply_X_eq_moebius (1 : K) (-d) 0 1 (by norm_num)
    refine ⟨φ, ?_⟩
    rw [hφ, map_one, map_zero, map_neg, one_mul, zero_mul, zero_add, div_one, ← sub_eq_add_neg]
    exact ⟨ord_placeInfty_X_sub_C d, ord_placeOfPoint_X_sub_C_self d⟩
  · obtain ⟨φ, hφ⟩ := RatFunc.exists_algEquiv_apply_X_eq_moebius (0 : K) 1 1 (-c) (by norm_num)
    refine ⟨φ, ?_⟩
    rw [hφ, map_one, map_zero, map_neg, one_mul, zero_mul, zero_add, one_div,
      ← sub_eq_add_neg, Place.ord_inv, Place.ord_inv, ord_placeOfPoint_X_sub_C_self,
      ord_placeInfty_X_sub_C, neg_neg]
    exact ⟨rfl, rfl⟩
  · have hcd : c ≠ d := fun h => hne (congrArg (placeOfPoint K) h)
    obtain ⟨φ, hφ⟩ := RatFunc.exists_algEquiv_apply_X_eq_moebius (1 : K) (-d) 1 (-c)
      (by rw [one_mul, mul_one]; exact sub_ne_zero.mpr (fun h => hcd (neg_inj.mp h)))
    have order (u : Place K (RatFunc K)) : u.ord (φ RatFunc.X) =
        u.ord (RatFunc.X - RatFunc.C d) - u.ord (RatFunc.X - RatFunc.C c) := by
      rw [hφ, map_one, one_mul, map_neg, map_neg, ← sub_eq_add_neg, ← sub_eq_add_neg,
        div_eq_mul_inv, u.ord_mul (X_sub_C_ne_zero d) (inv_ne_zero (X_sub_C_ne_zero c)),
        u.ord_inv]
      exact (sub_eq_add_neg _ _).symm
    refine ⟨φ, ?_⟩
    rw [order, order, ord_placeOfPoint_X_sub_C_self, ord_placeOfPoint_X_sub_C_self,
      ord_placeOfPoint_X_sub_C_of_ne hcd, ord_placeOfPoint_X_sub_C_of_ne hcd.symm,
      zero_sub, sub_zero]
    exact ⟨rfl, rfl⟩

end LMOB

end RationalFunctionField_exists_algEquiv_congrRingEquiv_placeInfty_eq_placeOfPoint_zero_eq
end AlgebraicCurves.Places.Rational.Proofs

namespace AlgebraicCurve.RationalFunctionField

open _root_.AlgebraicCurves.Places.Rational.Proofs in
open RationalFunctionField_exists_algEquiv_congrRingEquiv_placeInfty_eq_placeOfPoint_zero_eq in
open AlgebraicCurve in
theorem exists_algEquiv_congrRingEquiv_placeInfty_eq_placeOfPoint_zero_eq
    (k : Type*) [Field k] [DecidableEq (RatFunc k)]
    (v w : Place k (RatFunc k)) (hvw : v ≠ w)
    (hv : v = RationalFunctionField.placeInfty k ∨ ∃ c : k, v = RationalFunctionField.placeOfPoint
      k c)
    (hw : w = RationalFunctionField.placeInfty k ∨ ∃ c : k, w = RationalFunctionField.placeOfPoint
      k c) :
    ∃ φ : RatFunc k ≃ₐ[k] RatFunc k,
      Place.congrRingEquiv φ.toRingEquiv (fun a => φ.commutes a) (RationalFunctionField.placeInfty
        k) = v ∧
      Place.congrRingEquiv φ.toRingEquiv (fun a => φ.commutes a)
        (RationalFunctionField.placeOfPoint k 0) = w := by
  obtain ⟨φ, pole, zero⟩ := LMOB.coordinate v w hvw hv hw
  let e := Place.congrEquiv φ.symm.toRingEquiv (fun a => φ.symm.commutes a)
  refine ⟨φ, ?_, ?_⟩
  · change e.symm (placeInfty k) = v
    apply e.symm_apply_eq.mpr
    symm
    apply eq_placeInfty_of_ord_X_neg
    rw [show (e v).ord RatFunc.X = v.ord (φ RatFunc.X) from LMOB.ord_congr_symm φ v _,
      pole]
    norm_num
  · change e.symm (placeOfPoint k 0) = w
    apply e.symm_apply_eq.mpr
    symm
    apply LMOB.eq_placeOfPoint_of_ord_pos
    rw [map_zero, sub_zero,
      show (e w).ord RatFunc.X = w.ord (φ RatFunc.X) from LMOB.ord_congr_symm φ w _, zero]
    exact zero_lt_one

end AlgebraicCurve.RationalFunctionField
end ProofImplementation
