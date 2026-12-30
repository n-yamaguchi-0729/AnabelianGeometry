/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.DiscriminantMinusTwentyEllipticMaps
public import Nyll.SchemeTheory.FunctionFields.RatFuncFinrankNormalizedFraction

/-! # The horizontal degrees of the discriminant −20 isogeny formulas -/

@[expose] public section

noncomputable section

open Polynomial

namespace AnabelianGeometry.PuncturedElliptic

variable {K : Type*} [Field K] [CharZero K] {b : K}
  (hb : b ^ 4 - 20 * b ^ 3 + 182 * b ^ 2 - 180 * b + 81 = 0)

omit [CharZero K] in
private theorem ratFunc_C_map_algebraMap (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := rfl

include hb in
/-- The two-isogeny's horizontal coordinate defines a rational map of degree two. -/
theorem discriminantMinusTwentyTwoX_finrank :
    let f := discriminantMinusTwentyTwoX (algebraMap K (RatFunc K) b) (RatFunc.X : RatFunc K)
    Module.finrank (IntermediateField.adjoin K {f}) (RatFunc K) = 2 := by
  intro f
  let a := discriminantMinusTwentyCoeff b
  let p : K[X] := X ^ 2 + C a * X + C b
  have hb₀ : b ≠ 0 := by
    intro h
    norm_num [h] at hb
  have hC : IsCoprime p X := by
    have hp : p.eval 0 ≠ 0 := by
      simpa only [p, eval_add, eval_mul, eval_pow, eval_X, eval_C,
        zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, zero_add] using hb₀
    simpa only [map_zero, sub_zero] using isCoprime_X_sub_C_of_eval_ne_zero p 0 hp
  have hD : p.natDegree = 2 := by
    rw [show p = X ^ 2 + C a * X + C b from rfl, natDegree_add_C]
    have hLe : (C a * X : K[X]).natDegree ≤ (C a).natDegree + (X : K[X]).natDegree :=
      natDegree_mul_le
    have hLt : (C a * X : K[X]).natDegree < (X ^ 2 : K[X]).natDegree :=
      lt_of_le_of_lt hLe (by rw [natDegree_C, natDegree_X, natDegree_pow, natDegree_X]; decide)
    rw [natDegree_add_eq_left_of_natDegree_lt hLt, natDegree_pow, natDegree_X]
  have hf : f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) X := by
    simp only [f, p, discriminantMinusTwentyTwoX, map_add, map_pow, map_mul,
      ratFunc_C_map_algebraMap, RatFunc.algebraMap_X, a, discriminantMinusTwentyCoeff,
      map_div₀, map_sub, map_ofNat]
  rw [hf, RatFunc.finrank_adjoin_fraction_of_monic_of_isCoprime p X monic_X hC, hD, natDegree_X]
  decide

include hb in
private theorem discriminantMinusTwentyQuotientX_finrank :
    let f := discriminantMinusTwentyQuotientX (algebraMap K (RatFunc K) b) (RatFunc.X : RatFunc K)
    Module.finrank (IntermediateField.adjoin K {f}) (RatFunc K) = 3 := by
  intro f
  let g : K[X] := X - C 1
  let q := g ^ 2
  let t := discriminantMinusTwentyQuotientT b
  let u := discriminantMinusTwentyQuotientU b
  let p : K[X] := X * q + C t * g + C u
  have hu : u ≠ 0 := by
    apply pow_ne_zero
    intro h
    have he := sub_eq_zero.mp h
    norm_num [he] at hb
  have hp : p.eval 1 ≠ 0 := by
    simpa only [p, q, g, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, sub_self,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, zero_add] using hu
  have hC : IsCoprime p q := (isCoprime_X_sub_C_of_eval_ne_zero p 1 hp).pow_right
  have hMonic : g.Monic := monic_X_sub_C 1
  have hG : g.natDegree = 1 := natDegree_X_sub_C 1
  have hQD : q.natDegree = 2 := by
    rw [show q = g ^ 2 from rfl, natDegree_pow, hG]
  have hP : p.natDegree = 3 := by
    rw [show p = X * q + C t * g + C u from rfl, natDegree_add_C]
    have hXQ : (X * q : K[X]).natDegree = 3 := by
      rw [natDegree_X_mul (hMonic.pow 2).ne_zero, hQD]
    have hLe : (C t * g : K[X]).natDegree ≤ (C t).natDegree + g.natDegree := natDegree_mul_le
    have hLT : (C t * g : K[X]).natDegree < (X * q : K[X]).natDegree :=
      lt_of_le_of_lt hLe (by rw [natDegree_C, hG, hXQ]; decide)
    rw [natDegree_add_eq_left_of_natDegree_lt hLT, hXQ]
  have hf : f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q := by
    simp only [f, p, q, g, discriminantMinusTwentyQuotientX, map_add, map_sub, map_mul, map_pow,
      ratFunc_C_map_algebraMap, map_one, t, u, discriminantMinusTwentyQuotientT,
      discriminantMinusTwentyQuotientU, map_ofNat, RatFunc.algebraMap_X]
  rw [hf, RatFunc.finrank_adjoin_fraction_of_monic_of_isCoprime p q (hMonic.pow 2) hC, hP, hQD]
  decide

include hb in
/-- The three-isogeny's horizontal coordinate defines a rational map of degree three. -/
theorem discriminantMinusTwentyThreeX_finrank :
    let f := discriminantMinusTwentyThreeX (algebraMap K (RatFunc K) b) (RatFunc.X : RatFunc K)
    Module.finrank (IntermediateField.adjoin K {f}) (RatFunc K) = 3 := by
  intro f
  let g := discriminantMinusTwentyQuotientX (algebraMap K (RatFunc K) b) (RatFunc.X : RatFunc K)
  let s := discriminantMinusTwentyScale b
  let r := discriminantMinusTwentyShift b
  have hf : f = g * algebraMap K (RatFunc K) s + algebraMap K (RatFunc K) r := by
    rw [mul_comm g]
    simp only [f, g, s, r, discriminantMinusTwentyThreeX, discriminantMinusTwentyShift,
      discriminantMinusTwentyScale, discriminantMinusTwentyCoeff, map_div₀, map_neg, map_pow,
      map_mul, map_sub, map_add, map_ofNat]
  rw [hf, IntermediateField.adjoin_simple_add_algebraMap,
    IntermediateField.adjoin_simple_mul_algebraMap g s (discriminantMinusTwentyScale_ne_zero hb)]
  exact discriminantMinusTwentyQuotientX_finrank hb

end AnabelianGeometry.PuncturedElliptic
