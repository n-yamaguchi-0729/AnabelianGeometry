/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.NumberTheory.RatFunc.Ostrowski
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.ValuationRings.OrdEqNegLogValuationSubringEq
public import Mathlib.FieldTheory.RatFunc.Basic
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncHasPrincipalDivisors
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
public import Nyll.AlgebraicCurves.Divisors.Evaluation

public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncDegreeEqZeroEqOrdAlgebraMap
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
import Nyll.AlgebraicCurves.Places.Rational.RatFuncMapDomainEqOrdDivMap

/-!
# Weil reciprocity on the rational line

Use the same generation argument twice. Fix a place p outside the divisor
of the test function. Functions with divisor [v] − [p] generate the group
of admissible functions modulo constants, by the degree formula. With p
at infinity the generators are linear. For the linear test, choose a finite
p and use ratios of linear polynomials instead.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Rational.Proofs.RationalFunctionField_weilReciprocity

noncomputable section

open Polynomial IsDedekindDomain WithZero IsLocalRing

open scoped Polynomial

namespace AlgebraicCurve
open _root_.AlgebraicCurve

scoped instance {K : Type*} [Field K] : HasPrincipalDivisors K (RatFunc K) :=
  RationalFunctionField.hasPrincipalDivisors K

namespace RationalFunctionField
open _root_.AlgebraicCurve.RationalFunctionField

variable {K : Type*} [Field K]

open AlgebraicCurves.Places.Rational.Proofs
open RationalFunctionField_mapDomain_eq_ord_div_map_of_primitive


/-- The divisor of a nonzero rational function. -/
def principalDivisor {f : RatFunc K} (hf : f ≠ 0) : Divisor K (RatFunc K) :=
  Finsupp.ofSupportFinite (fun v => v.ord f) (finite_setOf_ord_ne_zero hf)

@[scoped simp]
theorem principalDivisor_apply {f : RatFunc K} (hf : f ≠ 0) (v : Place K (RatFunc K)) :
    principalDivisor hf v = v.ord f := rfl

theorem principalDivisor_isPrincipal {f : RatFunc K} (hf : f ≠ 0) :
    (principalDivisor hf).IsPrincipal :=
  ⟨f, hf, principalDivisor_apply hf⟩

theorem degree_principalDivisor {f : RatFunc K} (hf : f ≠ 0) :
    Divisor.degree (principalDivisor hf) = 0 :=
  degree_eq_zero_of_forall_eq_ord _ (principalDivisor_apply hf)

theorem sum_ord_mul_deg_eq_zero {f : RatFunc K} (hf : f ≠ 0) :
    ∑ v ∈ (finite_setOf_ord_ne_zero hf).toFinset, v.ord f * (v.deg : ℤ) = 0 := by
  exact (Divisor.degree_sum (principalDivisor hf)).symm.trans (degree_principalDivisor hf)

theorem evalAt_placeOfPoint_X_sub_C (a b : K) :
    (placeOfPoint K a).evalAt (algebraMap K[X] (RatFunc K) (X - C b)) = a - b := by
  rw [evalAt_placeOfPoint_algebraMap, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private theorem linear_ne_zero (a : K) :
    algebraMap K[X] (RatFunc K) (X - C a) ≠ 0 :=
  RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a)

section PlaceInfty

variable [DecidableEq (RatFunc K)]

theorem evalAt_placeInfty_X_sub_C_div (a a₀ : K) :
    (placeInfty K).evalAt
        (algebraMap K[X] (RatFunc K) (X - C a) / algebraMap K[X] (RatFunc K) (X - C a₀))
      = 1 := by
  let v := placeInfty K
  let L (b : K) := algebraMap K[X] (RatFunc K) (X - C b)
  have pole (b : K) : v.ord (L b) = -1 := by
    rw [show v.ord (L b) = _ from ord_placeInfty_algebraMap (X_sub_C_ne_zero b),
      natDegree_X_sub_C, Nat.cast_one]
  have unit : L a / L a₀ ∈ v.toValuationSubring := by
    apply v.mem_of_ord_nonneg (div_ne_zero (linear_ne_zero a) (linear_ne_zero a₀))
    erw [Ws14Port.ord_div_eq v (linear_ne_zero a) (linear_ne_zero a₀), pole a, pole a₀, sub_self]
  refine (v.evalAt_congr unit (one_mem _) ?_).trans v.evalAt_one
  have diff : L a - L a₀ = algebraMap K (RatFunc K) (a₀ - a) := by
    unfold L
    rw [← map_sub, sub_sub_sub_cancel_left, ← map_sub, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]
  rw [div_sub_one (linear_ne_zero a₀), diff]
  by_cases h : a₀ - a = 0
  · exact .inl (by rw [h, map_zero, zero_div])
  · have nz := (map_ne_zero (algebraMap K (RatFunc K))).mpr h
    right
    rw [Ws14Port.ord_div_eq v nz (linear_ne_zero a₀), v.ord_algebraMap, pole]
    exact Int.zero_lt_one

end PlaceInfty

section CrossRatio

variable [DecidableEq (RatFunc K)]

theorem principalDivisor_X_sub_C (b : K) :
    principalDivisor (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b))
      = Finsupp.single (placeOfPoint K b) 1 + Finsupp.single (placeInfty K) (-1) := by
  exact Finsupp.ext (ord_X_sub_C K b)

omit [DecidableEq (RatFunc K)] in
theorem ord_X_sub_C_placeOfPoint_of_ne {a b : K} (hab : a ≠ b) :
    (placeOfPoint K a).ord (algebraMap K[X] (RatFunc K) (X - C b)) = 0 := by
  classical
  have h := congrArg (fun D : Divisor K (RatFunc K) => D (placeOfPoint K a))
    (principalDivisor_X_sub_C b)
  simpa only [principalDivisor_apply, add_apply,
    Finsupp.single_eq_of_ne ((placeOfPoint_injective K).ne hab),
    Finsupp.single_eq_of_ne (placeOfPoint_ne_placeInfty K a), zero_add] using h

omit [DecidableEq (RatFunc K)] in
theorem ord_X_sub_C_placeOfPoint_self (b : K) :
    (placeOfPoint K b).ord (algebraMap K[X] (RatFunc K) (X - C b)) = 1 := by
  classical
  simpa only [add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (placeOfPoint_ne_placeInfty K b), add_zero] using
    ord_X_sub_C K b (placeOfPoint K b)

theorem ord_X_sub_C_placeInfty (b : K) :
    (placeInfty K).ord (algebraMap K[X] (RatFunc K) (X - C b)) = -1 := by
  simpa only [natDegree_X_sub_C, Nat.cast_one] using
    ord_placeInfty_algebraMap (X_sub_C_ne_zero b)

omit [DecidableEq (RatFunc K)] in
theorem isRational_placeOfPoint (a : K) : (placeOfPoint K a).IsRational :=
  (Place.isRational_iff_deg_eq_one _).2 (deg_placeOfPoint K a)

omit [DecidableEq (RatFunc K)] in
theorem principalDivisor_X_sub_C_div (a a₀ : K) :
    principalDivisor (div_ne_zero (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a))
        (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a₀)))
      = Finsupp.single (placeOfPoint K a) 1 + Finsupp.single (placeOfPoint K a₀) (-1) := by
  classical
  have diff : principalDivisor (div_ne_zero (linear_ne_zero a) (linear_ne_zero a₀)) =
      principalDivisor (linear_ne_zero a) - principalDivisor (linear_ne_zero a₀) :=
    Finsupp.ext fun v => Ws14Port.ord_div_eq v (linear_ne_zero a) (linear_ne_zero a₀)
  rw [diff, principalDivisor_X_sub_C, principalDivisor_X_sub_C, add_sub_add_right_eq_sub,
    Finsupp.single_neg, sub_eq_add_neg]

omit [DecidableEq (RatFunc K)] in
theorem evalAt_placeOfPoint_X_sub_C_div (a a₀ : K) {b : K} (hba₀ : b ≠ a₀) :
    (placeOfPoint K b).evalAt
        (algebraMap K[X] (RatFunc K) (X - C a) / algebraMap K[X] (RatFunc K) (X - C a₀))
      = (b - a) / (b - a₀) := by
  let v := placeOfPoint K b
  let L (x : K) := algebraMap K[X] (RatFunc K) (X - C x)
  have regular (x : K) : L x ∈ v.toValuationSubring := algebraMap_mem_ofHeightOneSpectrum K _ _
  have unit : v.ord (L a₀) = 0 := ord_X_sub_C_placeOfPoint_of_ne hba₀
  have mem : L a / L a₀ ∈ v.toValuationSubring := by
    apply v.mem_of_ord_nonneg (div_ne_zero (linear_ne_zero a) (linear_ne_zero a₀))
    rw [Ws14Port.ord_div_eq _ (linear_ne_zero a) (linear_ne_zero a₀), unit, sub_zero]
    exact v.ord_nonneg_of_mem (regular a)
  apply (eq_div_iff (sub_ne_zero.mpr hba₀)).mpr
  rw [← evalAt_placeOfPoint_X_sub_C b a₀, ← v.evalAt_mul (isRational_placeOfPoint b) mem
    (regular a₀), div_mul_cancel₀ _ (linear_ne_zero a₀)]
  exact evalAt_placeOfPoint_X_sub_C b a

end CrossRatio

section Reciprocity

variable [IsAlgClosed K] [DecidableEq (RatFunc K)]

omit [DecidableEq (RatFunc K)] in
theorem isRational_of_isAlgClosed (v : Place K (RatFunc K)) : v.IsRational :=
  (Place.isRational_iff_deg_eq_one v).mpr (deg_eq_one_of_isAlgClosed K v)

omit [IsAlgClosed K] [DecidableEq (RatFunc K)] in
theorem algebraMap_const_ne_zero {c : K} (hc : c ≠ 0) : algebraMap K (RatFunc K) c ≠ 0 := by
  exact (map_ne_zero (algebraMap K (RatFunc K))).mpr hc

local instance : DecidableEq (Place K (RatFunc K)) := Classical.decEq _

omit [IsAlgClosed K] [DecidableEq (RatFunc K)] in
theorem ord_ne_zero_of_mem_support {g : RatFunc K} (hg : g ≠ 0) {v : Place K (RatFunc K)}
    (hv : v ∈ (principalDivisor hg).support) : v.ord g ≠ 0 := by
  exact Finsupp.mem_support_iff.mp hv

omit [DecidableEq (RatFunc K)] in
theorem sum_ord_eq_zero {f : RatFunc K} (hf : f ≠ 0) :
    ∑ v ∈ (principalDivisor hf).support, v.ord f = 0 := by
  have h := (Divisor.degree_sum (principalDivisor hf)).symm.trans (degree_principalDivisor hf)
  simpa only [principalDivisor_apply, deg_eq_one_of_isAlgClosed K, Nat.cast_one, mul_one] using h

omit [IsAlgClosed K] [DecidableEq (RatFunc K)] in
theorem zpow_sum_eq_prod {c : K} (hc : c ≠ 0) {ι : Type*} (s : Finset ι) (n : ι → ℤ) :
    ∏ i ∈ s, c ^ n i = c ^ (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Finset.prod_empty.trans (by rw [Finset.sum_empty, zpow_zero])
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, zpow_add₀ hc, Finset.prod_insert hi, ih]

omit [IsAlgClosed K] [DecidableEq (RatFunc K)] in
theorem principalDivisor_congr {f g : RatFunc K} (hf : f ≠ 0) (hg : g ≠ 0) (h : f = g) :
    principalDivisor hf = principalDivisor hg := by
  exact Finsupp.ext fun v => congrArg v.ord h

omit [DecidableEq (RatFunc K)] in
theorem reciprocity_algebraMap_right {f : RatFunc K} (hf : f ≠ 0) {c : K} (hc : c ≠ 0) :
    Divisor.evalFun f (principalDivisor (algebraMap_const_ne_zero hc))
      = Divisor.evalFun (algebraMap K (RatFunc K) c) (principalDivisor hf) := by
  have trivial : principalDivisor (algebraMap_const_ne_zero hc) = 0 :=
    Finsupp.ext fun v => v.ord_algebraMap c
  rw [trivial, Divisor.evalFun_zero, Divisor.evalFun_def]
  simp only [Place.evalAt_algebraMap, principalDivisor_apply, zpow_sum_eq_prod hc,
    sum_ord_eq_zero hf, zpow_zero]

omit [DecidableEq (RatFunc K)] in
private theorem unitsOnSupport {f g : RatFunc K} (hf : f ≠ 0) (hg : g ≠ 0)
    (hd : ∀ v : Place K (RatFunc K), v.ord f = 0 ∨ v.ord g = 0) :
    (∀ v ∈ (principalDivisor hg).support, v.evalAt f ≠ 0) ∧
    (∀ v ∈ (principalDivisor hf).support, g ∈ v.toValuationSubring) :=
  ⟨fun v mem => v.evalAt_ne_zero (isRational_of_isAlgClosed v) hf
      ((hd v).resolve_right (ord_ne_zero_of_mem_support hg mem)),
    fun v mem => v.mem_of_ord_nonneg hg ((hd v).resolve_left
      (ord_ne_zero_of_mem_support hf mem)).ge⟩

omit [DecidableEq (RatFunc K)] in
theorem reciprocity_mul_right {f g₁ g₂ : RatFunc K} (hf : f ≠ 0) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (hd₁ : ∀ v : Place K (RatFunc K), v.ord f = 0 ∨ v.ord g₁ = 0)
    (hd₂ : ∀ v : Place K (RatFunc K), v.ord f = 0 ∨ v.ord g₂ = 0)
    (h₁ : Divisor.evalFun f (principalDivisor hg₁) = Divisor.evalFun g₁ (principalDivisor hf))
    (h₂ : Divisor.evalFun f (principalDivisor hg₂)
      = Divisor.evalFun g₂ (principalDivisor hf)) :
    Divisor.evalFun f (principalDivisor (mul_ne_zero hg₁ hg₂))
      = Divisor.evalFun (g₁ * g₂) (principalDivisor hf) := by
  obtain ⟨u, a⟩ := unitsOnSupport hf hg₁ hd₁
  obtain ⟨v, b⟩ := unitsOnSupport hf hg₂ hd₂
  have e : principalDivisor (mul_ne_zero hg₁ hg₂) =
      principalDivisor hg₁ + principalDivisor hg₂ := Finsupp.ext fun w => w.ord_mul hg₁ hg₂
  rw [e, Divisor.evalFun_add f u v,
    Divisor.evalFun_mul (fun w _ => isRational_of_isAlgClosed w) a b]
  exact congrArg₂ (· * ·) h₁ h₂

omit [DecidableEq (RatFunc K)] in
theorem reciprocity_mul_left {f₁ f₂ g : RatFunc K} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hg : g ≠ 0)
    (hd₁ : ∀ v : Place K (RatFunc K), v.ord f₁ = 0 ∨ v.ord g = 0)
    (hd₂ : ∀ v : Place K (RatFunc K), v.ord f₂ = 0 ∨ v.ord g = 0)
    (h₁ : Divisor.evalFun f₁ (principalDivisor hg) = Divisor.evalFun g (principalDivisor hf₁))
    (h₂ : Divisor.evalFun f₂ (principalDivisor hg)
      = Divisor.evalFun g (principalDivisor hf₂)) :
    Divisor.evalFun (f₁ * f₂) (principalDivisor hg)
      = Divisor.evalFun g (principalDivisor (mul_ne_zero hf₁ hf₂)) :=
  by
    symm
    exact reciprocity_mul_right hg hf₁ hf₂ (fun v => Or.symm (hd₁ v)) (fun v => Or.symm (hd₂ v))
      h₁.symm h₂.symm

omit [DecidableEq (RatFunc K)] in
theorem reciprocity_zpow_right {f g : RatFunc K} (hf : f ≠ 0) (hg : g ≠ 0) (n : ℤ)
    (hd : ∀ v : Place K (RatFunc K), v.ord f = 0 ∨ v.ord g = 0)
    (h : Divisor.evalFun f (principalDivisor hg)
      = Divisor.evalFun g (principalDivisor hf)) :
    Divisor.evalFun f (principalDivisor (zpow_ne_zero n hg))
      = Divisor.evalFun (g ^ n) (principalDivisor hf) := by
  have e : principalDivisor (zpow_ne_zero n hg) = n • principalDivisor hg := by
    apply Finsupp.ext
    intro v
    simpa only [smul_apply, smul_eq_mul, principalDivisor_apply] using v.ord_zpow g n
  rw [e, Divisor.evalFun_zsmul, Divisor.evalFun_zpow_left hg n
    (fun w _ => isRational_of_isAlgClosed w)
    (fun w m => (hd w).resolve_left (ord_ne_zero_of_mem_support hf m))]
  exact congrArg (· ^ n) h

omit [DecidableEq (RatFunc K)] in
theorem reciprocity_zpow_left {f g : RatFunc K} (hf : f ≠ 0) (hg : g ≠ 0) (n : ℤ)
    (hd : ∀ v : Place K (RatFunc K), v.ord f = 0 ∨ v.ord g = 0)
    (h : Divisor.evalFun f (principalDivisor hg)
      = Divisor.evalFun g (principalDivisor hf)) :
    Divisor.evalFun (f ^ n) (principalDivisor hg)
      = Divisor.evalFun g (principalDivisor (zpow_ne_zero n hf)) :=
  by
    symm
    refine reciprocity_zpow_right hg hf n ?_ h.symm
    exact fun w => Or.symm (hd w)

omit [IsAlgClosed K] in
omit [DecidableEq (RatFunc K)] in
theorem crossRatio_reciprocity {a a₀ b : K} (hba : b ≠ a) (hba₀ : b ≠ a₀) :
    Divisor.evalFun
        (algebraMap K[X] (RatFunc K) (X - C a) / algebraMap K[X] (RatFunc K) (X - C a₀))
        (principalDivisor (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)))
      = Divisor.evalFun (algebraMap K[X] (RatFunc K) (X - C b))
        (principalDivisor (div_ne_zero (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a))
          (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a₀)))) := by
  classical
  have num := evalAt_placeOfPoint_X_sub_C_div a a₀ hba₀
  have den := evalAt_placeInfty_X_sub_C_div a a₀
  have left := evalAt_placeOfPoint_X_sub_C a b
  have right := evalAt_placeOfPoint_X_sub_C a₀ b
  rw [principalDivisor_X_sub_C, principalDivisor_X_sub_C_div,
    Divisor.evalFun_single_sub_single _ (num.trans_ne
      (div_ne_zero (sub_ne_zero.mpr hba) (sub_ne_zero.mpr hba₀))) (den.trans_ne one_ne_zero),
    Divisor.evalFun_single_sub_single _ (left.trans_ne (sub_ne_zero.mpr hba.symm))
      (right.trans_ne (sub_ne_zero.mpr hba₀.symm)), num, den, div_one, left, right]
  exact (neg_div_neg_eq (b - a) (b - a₀)).symm.trans
    (congrArg₂ (· / ·) (neg_sub b a) (neg_sub b a₀))

omit [DecidableEq (RatFunc K)] in
theorem reciprocity_of_forall_ord_eq_zero {f g : RatFunc K} (hf : f ≠ 0) (hg : g ≠ 0)
    (hzero : ∀ v : Place K (RatFunc K), v.ord g = 0) :
    Divisor.evalFun f (principalDivisor hg) = Divisor.evalFun g (principalDivisor hf) := by
  obtain ⟨a, ha, eq⟩ := exists_algebraMap_of_forall_ord_eq_zero hg hzero
  subst g
  exact reciprocity_algebraMap_right hf ha

omit [IsAlgClosed K] [DecidableEq (RatFunc K)] in
theorem ord_div_zpow (v : Place K (RatFunc K)) {g h : RatFunc K} (hg : g ≠ 0) (hh : h ≠ 0)
    (m : ℤ) : v.ord (g / h ^ m) = v.ord g - m * v.ord h := by
  exact (Ws14Port.ord_div_eq v hg (zpow_ne_zero m hh)).trans
    (congrArg (v.ord g - ·) (v.ord_zpow h m))

omit [IsAlgClosed K] in
theorem ord_X_sub_C_eq_zero_of_ne (b : K) {v : Place K (RatFunc K)}
    (hvb : v ≠ placeOfPoint K b) (hvinf : v ≠ placeInfty K) :
    v.ord (algebraMap K[X] (RatFunc K) (X - C b)) = 0 := by
  simpa only [add_apply, Finsupp.single_eq_of_ne hvb, Finsupp.single_eq_of_ne hvinf,
    zero_add] using ord_X_sub_C K b v

omit [DecidableEq (RatFunc K)] in
private theorem fromPairs {f : RatFunc K} (hf : f ≠ 0) (p : Place K (RatFunc K))
    (hp : p.ord f = 0)
    (pairs : ∀ v : Place K (RatFunc K), v ≠ p → v.ord f = 0 →
      ∃ (h : RatFunc K) (hh : h ≠ 0),
        principalDivisor hh = Finsupp.single v 1 + Finsupp.single p (-1) ∧
        Divisor.evalFun f (principalDivisor hh) = Divisor.evalFun h (principalDivisor hf))
    {g : RatFunc K} (hg : g ≠ 0)
    (hd : ∀ v : Place K (RatFunc K), v.ord f = 0 ∨ v.ord g = 0) :
    Divisor.evalFun f (principalDivisor hg) = Divisor.evalFun g (principalDivisor hf) := by
  let S := (principalDivisor hg).support
  have covers : ∀ v : Place K (RatFunc K), v ≠ p → v.ord g ≠ 0 → v ∈ S :=
    fun _ _ nz => Finsupp.mem_support_iff.mpr nz
  clear_value S
  induction S using Finset.induction_on generalizing g with
  | empty =>
    have away (v : Place K (RatFunc K)) (ne : v ≠ p) : v.ord g = 0 :=
      Classical.byContradiction fun nz => Finset.notMem_empty v (covers v ne nz)
    apply reciprocity_of_forall_ord_eq_zero hf hg
    intro v
    by_cases eq : v = p
    · subst v
      have unique : ∑ u ∈ (principalDivisor hg).support, u.ord g = p.ord g :=
        Finset.sum_eq_single p (fun u _ ne => away u ne)
          (fun out => Classical.byContradiction fun nz => out (Finsupp.mem_support_iff.mpr nz))
      exact unique.symm.trans (sum_ord_eq_zero hg)
    exact away v eq
  | @insert v T _ ih =>
    by_cases active : v ≠ p ∧ v.ord g ≠ 0
    · have regular := (hd v).resolve_right active.2
      obtain ⟨h, hh, divh, test⟩ := pairs v active.1 regular
      have ord (u : Place K (RatFunc K)) : u.ord h =
          (Finsupp.single v (1 : ℤ) + Finsupp.single p (-1) : Divisor K (RatFunc K)) u :=
        DFunLike.congr_fun divh u
      have off (u : Place K (RatFunc K)) (uv : u ≠ v) (up : u ≠ p) : u.ord h = 0 := by
        rw [ord, add_apply, Finsupp.single_eq_of_ne uv,
          Finsupp.single_eq_of_ne up, add_zero]
      have one : v.ord h = 1 := by
        rw [ord, add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne active.1, add_zero]
      have dis : ∀ u : Place K (RatFunc K), u.ord f = 0 ∨ u.ord h = 0 := by
        intro u
        by_cases a : u = v
        · exact .inl (a.symm ▸ regular)
        by_cases b : u = p
        · exact .inl (b.symm ▸ hp)
        exact .inr (off u a b)
      let m := v.ord g
      let q := g / h ^ m
      have hn := zpow_ne_zero m hh
      have hq : q ≠ 0 := div_ne_zero hg hn
      have d : ∀ u : Place K (RatFunc K), u.ord f = 0 ∨ u.ord (h ^ m) = 0 := by
        intro u
        refine (dis u).imp_right fun zero => ?_
        rw [u.ord_zpow, zero, mul_zero]
      have dq : ∀ u : Place K (RatFunc K), u.ord f = 0 ∨ u.ord q = 0 := by
        intro u
        by_cases z : u.ord f = 0
        · exact .inl z
        exact .inr ((Ws14Port.ord_div_eq u hg hn).trans
          (sub_eq_zero.mpr (((hd u).resolve_left z).trans ((d u).resolve_left z).symm)))
      have smaller : ∀ u : Place K (RatFunc K), u ≠ p → u.ord q ≠ 0 → u ∈ T := by
        intro u up nz
        rw [show u.ord q = _ from ord_div_zpow u hg hh m] at nz
        by_cases uv : u = v
        · subst u
          rw [one, mul_one] at nz
          exact (nz (sub_self _)).elim
        rw [off u uv up, mul_zero, sub_zero] at nz
        exact (Finset.mem_insert.mp (covers u up nz)).resolve_left uv
      have product := reciprocity_mul_right hf hq hn dq d (ih hq dq smaller)
        (reciprocity_zpow_right hf hh m dis test)
      have eq : q * h ^ m = g := div_mul_cancel₀ _ hn
      rw [principalDivisor_congr (mul_ne_zero hq hn) hg eq, eq] at product
      exact product
    · refine ih hg hd fun u up nz => ?_
      exact (Finset.mem_insert.mp (covers u up nz)).resolve_left
        (fun eq => active (eq ▸ (show u ≠ p ∧ u.ord g ≠ 0 from ⟨up, nz⟩)))

theorem reciprocity_linear (b : K) :
    ∀ (n : ℕ) (f : RatFunc K) (hf : f ≠ 0),
      (placeInfty K).ord f = 0 → (placeOfPoint K b).ord f = 0 →
      (principalDivisor hf).support.card ≤ n →
      Divisor.evalFun f
          (principalDivisor (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)))
        = Divisor.evalFun (algebraMap K[X] (RatFunc K) (X - C b)) (principalDivisor hf) := by
  intro _ f hf infinity finite _
  obtain ⟨c, cb⟩ := exists_ne b
  symm
  refine fromPairs (linear_ne_zero b) (placeOfPoint K c)
    (ord_X_sub_C_placeOfPoint_of_ne cb) ?_ hf ?_
  · intro v ne zero
    have notInf : v ≠ placeInfty K := by
      intro e
      subst v
      rw [ord_X_sub_C_placeInfty] at zero
      exact (neg_ne_zero.mpr one_ne_zero) zero
    obtain ⟨a, rfl⟩ := (eq_placeOfPoint_or_eq_placeInfty K v).resolve_right notInf
    have ba : b ≠ a := by
      rintro rfl
      rw [ord_X_sub_C_placeOfPoint_self] at zero
      exact one_ne_zero zero
    exact ⟨_, div_ne_zero (linear_ne_zero a) (linear_ne_zero c),
      principalDivisor_X_sub_C_div a c, (crossRatio_reciprocity ba cb.symm).symm⟩
  · intro v
    by_cases a : v = placeOfPoint K b
    · exact .inr (a.symm ▸ finite)
    by_cases e : v = placeInfty K
    · exact .inr (e.symm ▸ infinity)
    exact .inl (ord_X_sub_C_eq_zero_of_ne b a e)

theorem reciprocity_of_ord_placeInfty_eq_zero :
    ∀ (n : ℕ) (f g : RatFunc K) (hf : f ≠ 0) (hg : g ≠ 0),
      (placeInfty K).ord f = 0 →
      (∀ v : Place K (RatFunc K), v.ord f = 0 ∨ v.ord g = 0) →
      ((principalDivisor hg).support.erase (placeInfty K)).card ≤ n →
      Divisor.evalFun f (principalDivisor hg) = Divisor.evalFun g (principalDivisor hf) := by
  intro _ f g hf hg regular disjoint _
  refine fromPairs hf (placeInfty K) regular ?_ hg disjoint
  intro v ne zero
  obtain ⟨a, rfl⟩ := (eq_placeOfPoint_or_eq_placeInfty K v).resolve_right ne
  exact ⟨_, linear_ne_zero a, principalDivisor_X_sub_C a,
    reciprocity_linear a _ f hf regular zero le_rfl⟩

end Reciprocity

end RationalFunctionField

end AlgebraicCurve

end

open Polynomial IsDedekindDomain WithZero IsLocalRing _root_.AlgebraicCurve AlgebraicCurve
  _root_.AlgebraicCurve.RationalFunctionField AlgebraicCurve.RationalFunctionField in
theorem _root_.AlgebraicCurve.RationalFunctionField.weilReciprocity (K : Type*) [Field K]
  [IsAlgClosed K] : WeilReciprocity K (RatFunc K) := by
  classical
  intro f g D E hf hg df dg disjoint _ _
  have first : D = principalDivisor hf := Finsupp.ext df
  have second : E = principalDivisor hg := Finsupp.ext dg
  subst D
  subst E
  have reduce {x y : RatFunc K} (hx : x ≠ 0) (hy : y ≠ 0)
      (dis : ∀ v : Place K (RatFunc K), v.ord x = 0 ∨ v.ord y = 0)
      (unit : (placeInfty K).ord x = 0) :
      Divisor.evalFun x (principalDivisor hy) = Divisor.evalFun y (principalDivisor hx) :=
    reciprocity_of_ord_placeInfty_eq_zero _ x y hx hy unit dis le_rfl
  exact (disjoint (placeInfty K)).elim (reduce hf hg disjoint)
    (fun unit => (reduce hg hf (fun v => (disjoint v).symm) unit).symm)

end AlgebraicCurves.Places.Rational.Proofs.RationalFunctionField_weilReciprocity
end ProofImplementation
