module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.FunctionFields.Constants.RatFuncRationalPairConstantExtension
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncAlgEquivCongrRingEquivPlaceInftyEqPlaceOfPointZeroEq
public import Nyll.AlgebraicCurves.Places.Rational.RationalCyclicBoundaryPlaces
public import Nyll.AnabelianGeometry.KummerTheory.RationalCyclicRamification

/-! # Literal rational covering places under a constant extension -/

public section

noncomputable section

open AlgebraicCurve AlgebraicCurve.RationalFunctionField
open AlgebraicCurves.Places.Rational.Proofs
open RationalFunctionField_exists_algEquiv_congrRingEquiv_placeInfty_eq_placeOfPoint_zero_eq.LMOB
open scoped RatFunc

attribute [local instance] Polynomial.algebra Classical.propDecidable

namespace AnabelianGeometry.KummerTheory

variable {k κ : Type} [Field k] [Field κ] [Algebra k κ]
  [Algebra.IsAlgebraic k κ] [Algebra.IsSeparable k κ]

/-- A finite label rational over the arithmetic constants has exactly the
same normalized place order in the geometric cover chart. -/
theorem ratFunc_constantExtension_placeOfPoint_orders (a : k) (f : RatFunc k) :
    (placeOfPoint κ (algebraMap k κ a)).ord (algebraMap (RatFunc k) (RatFunc κ) f) =
      (placeOfPoint k a).ord f := by
  classical
  let W := placeOfPoint κ (algebraMap k κ a)
  let : Algebra.IsIntegral (RatFunc k) (RatFunc κ) := ratFunc_constantExtension_isIntegral
  let V := (W.forgetConstants (K := k)).restrict (RatFunc k)
  let x : RatFunc k := RatFunc.X - RatFunc.C a
  have hC : algebraMap (RatFunc k) (RatFunc κ) (RatFunc.C a) = RatFunc.C (algebraMap k κ a) := by
    rw [← RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_eq_C,
      ← IsScalarTower.algebraMap_apply k (RatFunc k) (RatFunc κ),
      IsScalarTower.algebraMap_apply k κ (RatFunc κ)]
  have hW : W.ord (algebraMap (RatFunc k) (RatFunc κ) x) = 1 := by
    dsimp only [x]
    rw [map_sub, ratFunc_constantExtension_map_X, hC]
    exact ord_placeOfPoint_X_sub_C_self (algebraMap k κ a)
  have hV : V.ord x = 1 := (ratFunc_constantExtension_all_place_orders W x).symm.trans hW
  have hVe : V = placeOfPoint k a := by
    by_contra hn
    have hpoly : algebraMap (Polynomial k) (RatFunc k) (Polynomial.X - Polynomial.C a) = x := by
      rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have h := hV
    rw [← hpoly, ord_X_sub_C, add_apply, Finsupp.single_eq_of_ne hn, zero_add] at h
    by_cases hi : V = placeInfty k
    · rw [hi, Finsupp.single_eq_same] at h
      omega
    · rw [Finsupp.single_eq_of_ne hi] at h
      omega
  exact (ratFunc_constantExtension_all_place_orders W f).trans (congrArg (fun v => v.ord f) hVe)

/-- Infinity keeps its normalized place order under the same constant extension. -/
theorem ratFunc_constantExtension_placeInfty_orders (f : RatFunc k) :
    (placeInfty κ).ord (algebraMap (RatFunc k) (RatFunc κ) f) = (placeInfty k).ord f := by
  let W := placeInfty κ
  let : Algebra.IsIntegral (RatFunc k) (RatFunc κ) := ratFunc_constantExtension_isIntegral
  let V := (W.forgetConstants (K := k)).restrict (RatFunc k)
  have hW : W.ord (algebraMap (RatFunc k) (RatFunc κ) RatFunc.X) = -1 := by
    rw [ratFunc_constantExtension_map_X]
    exact ord_placeInfty_X κ
  have hV : V.ord (RatFunc.X : RatFunc k) = -1 :=
    (ratFunc_constantExtension_all_place_orders W RatFunc.X).symm.trans hW
  have hVe : V = placeInfty k := by
    apply ratFunc_eq_placeInfty_of_power_ord_neg 1 V
    rw [pow_one, hV]
    omega
  exact (ratFunc_constantExtension_all_place_orders W f).trans (congrArg (fun v => v.ord f) hVe)

end AnabelianGeometry.KummerTheory
