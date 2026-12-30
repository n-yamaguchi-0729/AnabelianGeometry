module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.RationalCyclicBoundaryLabels
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncAlgEquivCongrRingEquivPlaceInftyEqPlaceOfPointZeroEq

/-! # Ramification indices at the literal cyclic-cover cusps

The original power map is totally ramified at zero and infinity. At each
nonzero finite radical it is unramified, as the linear factors of the
split power polynomial have distinct labels.
-/

public section

noncomputable section

open AlgebraicCurve
open AlgebraicCurve.RationalFunctionField
open AlgebraicCurves.Places.Rational.Proofs.RationalFunctionField_isPrincipal_of_degree_eq_zero
open AlgebraicCurves.Places.Rational.Proofs
open RationalFunctionField_exists_algEquiv_congrRingEquiv_placeInfty_eq_placeOfPoint_zero_eq.LMOB
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] Classical.propDecidable Polynomial.algebra

variable {k : Type} [Field k]

/-- The actual place above zero has the full power-map index. -/
theorem ramificationIndexAlong_ratFuncPower_zero (n : ℕ) (hn : 0 < n) :
    (placeOfPoint k (0 : k)).ramificationIndexAlong (ratFuncPowerHom k n hn) = n := by
  have h := Place.ord_restrictAlong (ratFuncPowerHom k n hn)
    (ratFuncPowerHom_isIntegral k n hn) (placeOfPoint k (0 : k)) (RatFunc.X : RatFunc k)
  rw [ratFuncPowerHom_X, ← zpow_natCast, Place.ord_zpow,
    ratFuncPower_restrict_placeOfPoint, zero_pow hn.ne', ord_placeOfPoint_zero_X,
    mul_one, mul_one] at h
  exact_mod_cast h.symm

/-- The actual infinite place remains infinite under the same power map. -/
theorem ratFuncPower_restrict_placeInfty (n : ℕ) (hn : 0 < n) :
    (placeInfty k).restrictAlong (ratFuncPowerHom k n hn) (ratFuncPowerHom_isIntegral k n hn) =
      placeInfty k := by
  have hneg : (placeInfty k).ord ((RatFunc.X : RatFunc k) ^ n) < 0 := by
    rw [← zpow_natCast, Place.ord_zpow, ord_placeInfty_X]
    omega
  have h := (Place.ord_restrictAlong_neg_iff (ratFuncPowerHom k n hn)
    (ratFuncPowerHom_isIntegral k n hn) (placeInfty k) (RatFunc.X : RatFunc k)).mpr
      (by rw [ratFuncPowerHom_X]; exact hneg)
  exact ratFunc_eq_placeInfty_of_power_ord_neg 1 _ (by simpa only [pow_one] using h)

/-- The original power map has full ramification at infinity as well. -/
theorem ramificationIndexAlong_ratFuncPower_infty (n : ℕ) (hn : 0 < n) :
    (placeInfty k).ramificationIndexAlong (ratFuncPowerHom k n hn) = n := by
  have h := Place.ord_restrictAlong (ratFuncPowerHom k n hn)
    (ratFuncPowerHom_isIntegral k n hn) (placeInfty k) (RatFunc.X : RatFunc k)
  rw [ratFuncPowerHom_X, ← zpow_natCast, Place.ord_zpow,
    ratFuncPower_restrict_placeInfty, ord_placeInfty_X] at h
  have he : ((placeInfty k).ramificationIndexAlong (ratFuncPowerHom k n hn) : ℤ) = n := by
    linarith
  exact_mod_cast he

/-- Each nonzero finite place is unramified in the split power cover. -/
theorem ramificationIndexAlong_ratFuncPower_nonzero
    (n : ℕ) (hn : 0 < n) {ζ : k} (hζ : IsPrimitiveRoot ζ n) (r : k) (hr : r ≠ 0) :
    (placeOfPoint k r).ramificationIndexAlong (ratFuncPowerHom k n hn) = 1 := by
  classical
  let g (i : ℕ) : RatFunc k := RatFunc.X - RatFunc.C (ζ ^ i * r)
  have hg (i : ℕ) : g i ≠ 0 := X_sub_C_ne_zero (ζ ^ i * r)
  have hfactor : (RatFunc.X : RatFunc k) ^ n - RatFunc.C (r ^ n) =
      ∏ i ∈ Finset.range n, g i := by
    have h := congrArg (algebraMap (Polynomial k) (RatFunc k))
      (X_pow_sub_C_eq_prod hζ hn (rfl : r ^ n = r ^ n))
    simpa only [g, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_prod] using h
  have hne (i : ℕ) (hi : i ∈ Finset.range n) (hi0 : i ≠ 0) : ζ ^ i * r ≠ r := by
    intro he
    have hpow : ζ ^ i = ζ ^ 0 :=
      mul_right_cancel₀ hr (he.trans (by rw [pow_zero, one_mul]))
    exact hi0 (hζ.pow_inj (Finset.mem_range.mp hi) hn hpow)
  have hord : (placeOfPoint k r).ord ((RatFunc.X : RatFunc k) ^ n - RatFunc.C (r ^ n)) = 1 := by
    rw [hfactor, AlgebraicCurve.RationalFunctionField.W2B.ord_prod
      (placeOfPoint k r) (Finset.range n) g (fun i _ => hg i)]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
    · change (placeOfPoint k r).ord (RatFunc.X - RatFunc.C (ζ ^ 0 * r)) = 1
      rw [pow_zero, one_mul, ord_placeOfPoint_X_sub_C_self]
    · intro i hi hi0
      exact ord_placeOfPoint_X_sub_C_of_ne (hne i hi hi0)
  let φ := ratFuncPowerHom k n hn
  have h := Place.ord_restrictAlong φ (ratFuncPowerHom_isIntegral k n hn)
    (placeOfPoint k r) ((RatFunc.X : RatFunc k) - RatFunc.C (r ^ n))
  have hφ : φ ((RatFunc.X : RatFunc k) - RatFunc.C (r ^ n)) =
      (RatFunc.X : RatFunc k) ^ n - RatFunc.C (r ^ n) := by
    rw [map_sub]
    change ratFuncPowerHom k n hn RatFunc.X - φ (RatFunc.C (r ^ n)) = _
    rw [ratFuncPowerHom_X]
    exact congrArg (fun y => (RatFunc.X : RatFunc k) ^ n - y) (φ.commutes (r ^ n))
  change (placeOfPoint k r).ord (φ _) = _ at h
  rw [hφ, hord] at h
  change 1 = ((placeOfPoint k r).ramificationIndexAlong (ratFuncPowerHom k n hn) : ℤ) *
    ((placeOfPoint k r).restrictAlong (ratFuncPowerHom k n hn)
      (ratFuncPowerHom_isIntegral k n hn)).ord _ at h
  rw [ratFuncPower_restrict_placeOfPoint, ord_placeOfPoint_X_sub_C_self, mul_one] at h
  exact_mod_cast h.symm

end AnabelianGeometry.KummerTheory
