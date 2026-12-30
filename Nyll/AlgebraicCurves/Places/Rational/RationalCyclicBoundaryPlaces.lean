/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AlgebraicCurves.Places.Rational.RatFuncSquareFibers
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncPrincipalDegreeEqZero
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.Tactic.NormNum

/-!
# Actual rational boundary places of cyclic covers

The original equation X^n=a is factored using the actual primitive root and selected
radical. The orders of its linear factors show that every place in the fibre is one of the
literal rational places. No rationality or exhaustion of the source boundary is an input.
-/

@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable

open AlgebraicCurve AlgebraicGeometry.ProjSpace
open AlgebraicCurves.Places.Rational.Proofs.RationalFunctionField_isPrincipal_of_degree_eq_zero
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

variable {k : Type} [Field k]

/-- The actual finite fibre of a power coordinate consists of the selected radical
multiplied by the literal powers of the primitive root. -/
theorem ratFunc_eq_standardPlace_of_hasValue_power
    (n : ℕ) (hn : 0 < n) (ζ : k) (hζ : IsPrimitiveRoot ζ n)
    (V : Place k (RatFunc k)) (a r : k) (hr : r ^ n = a)
    (hV : V.HasValue ((RatFunc.X : RatFunc k) ^ n) a) :
    ∃ i ∈ Finset.range n, V = RationalFunctionField.placeOfPoint k (ζ ^ i * r) := by
  classical
  let g (i : ℕ) : RatFunc k :=
    algebraMap (Polynomial k) (RatFunc k) (Polynomial.X - Polynomial.C (ζ ^ i * r))
  have hg (i : ℕ) : g i ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (ζ ^ i * r))
  have hfactor : (RatFunc.X : RatFunc k) ^ n - algebraMap k (RatFunc k) a =
      ∏ i ∈ Finset.range n, g i := by
    have hconst : algebraMap (Polynomial k) (RatFunc k) (Polynomial.C a) =
        algebraMap k (RatFunc k) a := by
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k (Polynomial k)]
    have h := congrArg (algebraMap (Polynomial k) (RatFunc k))
      (X_pow_sub_C_eq_prod hζ hn hr)
    simpa only [g, map_sub, map_pow, RatFunc.algebraMap_X, hconst, map_prod] using h
  have hne : (RatFunc.X : RatFunc k) ^ n - algebraMap k (RatFunc k) a ≠ 0 := by
    rw [hfactor]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hg i
  have hpos : 0 < V.ord ((RatFunc.X : RatFunc k) ^ n -
      algebraMap k (RatFunc k) a) := by
    rcases ((V.hasValue_iff_mem_and_eq_or_ord_sub_pos _ a).mp hV).2 with h | h
    · exact (hne (sub_eq_zero.mpr h)).elim
    · exact h
  by_contra hnone
  have hle (i : ℕ) (hi : i ∈ Finset.range n) : V.ord (g i) ≤ 0 := by
    have hplace : V ≠ RationalFunctionField.placeOfPoint k (ζ ^ i * r) :=
      fun h => hnone ⟨i, hi, h⟩
    dsimp only [g]
    rw [RationalFunctionField.ord_X_sub_C, add_apply,
      Finsupp.single_eq_of_ne hplace, zero_add]
    by_cases hI : V = RationalFunctionField.placeInfty k
    · rw [hI, Finsupp.single_eq_same]
      norm_num
    · rw [Finsupp.single_eq_of_ne hI]
  have hord :=
    AlgebraicCurve.RationalFunctionField.W2B.ord_prod V (Finset.range n) g (fun i _ => hg i)
  rw [hfactor, hord] at hpos
  exact hpos.not_ge (Finset.sum_nonpos hle)

/-- A pole of the actual positive power coordinate is the original infinite place. -/
theorem ratFunc_eq_placeInfty_of_power_ord_neg
    (n : ℕ) (V : Place k (RatFunc k))
    (hneg : V.ord ((RatFunc.X : RatFunc k) ^ n) < 0) :
    V = RationalFunctionField.placeInfty k := by
  classical
  by_contra hI
  have hX0 :
      algebraMap (Polynomial k) (RatFunc k) (Polynomial.X - Polynomial.C 0) =
        RatFunc.X := by rw [Polynomial.C_0, sub_zero, RatFunc.algebraMap_X]
  have hxnonneg : 0 ≤ V.ord (RatFunc.X : RatFunc k) := by
    rw [← hX0, RationalFunctionField.ord_X_sub_C, add_apply,
      Finsupp.single_eq_of_ne hI, add_zero]
    by_cases h0 : V = RationalFunctionField.placeOfPoint k 0
    · rw [h0, Finsupp.single_eq_same]
      norm_num
    · rw [Finsupp.single_eq_of_ne h0]
  rw [← zpow_natCast, V.ord_zpow] at hneg
  exact hneg.not_ge (mul_nonneg (Int.natCast_nonneg n) hxnonneg)

/-- All actual cyclic boundary places are rational, with the chosen radical labels. -/
theorem ratFunc_isRational_of_power_boundary
    {ι : Type} (n : ℕ) (hn : 0 < n) (ζ : k) (hζ : IsPrimitiveRoot ζ n)
    (values roots : ι → k) (hroots : ∀ i, roots i ^ n = values i)
    (V : Place k (RatFunc k))
    (hV : V.ord ((RatFunc.X : RatFunc k) ^ n) < 0 ∨
      ∃ i, V.HasValue ((RatFunc.X : RatFunc k) ^ n) (values i)) : V.IsRational := by
  rcases hV with h | ⟨i, h⟩
  · rw [ratFunc_eq_placeInfty_of_power_ord_neg n V h]
    have hv : ((1 : k), (0 : k)) ≠ 0 := fun he => one_ne_zero (congrArg Prod.fst he)
    rw [← literalRationalPuncturePlace_eq_placeInfty k (1, 0) hv rfl]
    exact literalRationalPuncturePlace_isRational k (1, 0) hv
  · obtain ⟨j, _hj, hplace⟩ := ratFunc_eq_standardPlace_of_hasValue_power
      n hn ζ hζ V (values i) (roots i) (hroots i) h
    rw [hplace]
    let c := ζ ^ j * roots i
    have hv : (c, (1 : k)) ≠ 0 := fun he => one_ne_zero (congrArg Prod.snd he)
    have he := literalRationalPuncturePlace_eq_placeOfPoint k (c, 1) hv one_ne_zero
    simp only [div_one] at he
    rw [← he]
    exact literalRationalPuncturePlace_isRational k (c, 1) hv

end AnabelianGeometry.KummerTheory
