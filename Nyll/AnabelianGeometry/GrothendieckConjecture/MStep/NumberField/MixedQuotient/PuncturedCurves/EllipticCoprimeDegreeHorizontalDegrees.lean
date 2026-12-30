/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.EllipticCoprimeDegreeMaps

/-! # The rational horizontal degrees of the two elliptic maps -/

@[expose] public section

noncomputable section

open Polynomial

namespace AnabelianGeometry.PuncturedElliptic

variable {K : Type*} [Field K]

private theorem isCoprime_X_sub_C_of_eval_ne_zero
    (p : K[X]) (a : K) (ha : p.eval a ≠ 0) : IsCoprime p (X - C a) := by
  have hdiv : X - C a ∣ p - C (p.eval a) := by
    apply dvd_iff_isRoot.mpr
    rw [Polynomial.IsRoot.def, eval_sub, eval_C, sub_self]
  obtain ⟨s, hs⟩ := hdiv
  have h : p = C (p.eval a) + (X - C a) * s := (sub_eq_iff_eq_add.mp hs).trans (add_comm _ _)
  have hc : IsCoprime (C (p.eval a)) (X - C a) :=
    ⟨C ((p.eval a)⁻¹), 0, by
      rw [zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ ha, map_one]⟩
  exact h.symm ▸ hc.add_mul_left_left s

private theorem horizontalDegree_fraction (p q : K[X]) (hQ : q.Monic) (hC : IsCoprime p q) :
    let f := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
    Module.finrank (IntermediateField.adjoin K {f}) (RatFunc K) = max p.natDegree q.natDegree := by
  intro f
  have hEq : f.num * q = p * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ.ne_zero).mpr rfl
  have hq : q ∣ f.denom := hC.symm.dvd_of_dvd_mul_left (hEq ▸ dvd_mul_left q f.num)
  have hD := eq_of_monic_of_associated f.monic_denom hQ
    (associated_of_dvd_dvd (RatFunc.denom_div_dvd p q) hq)
  have hN : f.num = p := by
    rw [hD] at hEq
    exact mul_right_cancel₀ hQ.ne_zero hEq
  rw [RatFunc.finrank_eq_max_natDegree, hN, hD]

private theorem ratFunc_C_map_algebraMap (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := rfl

variable [CharZero K] {b : K} (hb : b ^ 2 - 18 * b + 9 = 0)

include hb

/-- The horizontal degree-two formula generates a subfield of index two in
the rational function field. -/
theorem degreeTwoX_finrank :
    let f := degreeTwoX (algebraMap K (RatFunc K) b) (RatFunc.X : RatFunc K)
    Module.finrank (IntermediateField.adjoin K {f}) (RatFunc K) = 2 := by
  intro f
  let a := 3 * (b - 1)
  let p : K[X] := X ^ 2 + C a * X + C b
  have hC : IsCoprime p X := by
    simpa using isCoprime_X_sub_C_of_eval_ne_zero p 0 (by
      simpa [p] using parameter_ne_zero hb)
  have hD : p.natDegree = 2 := by
    rw [show p = X ^ 2 + C a * X + C b from rfl, natDegree_add_C]
    have hLe : (C a * X : K[X]).natDegree ≤ (C a).natDegree + (X : K[X]).natDegree :=
      natDegree_mul_le
    have hLt : (C a * X : K[X]).natDegree < (X ^ 2 : K[X]).natDegree :=
      lt_of_le_of_lt hLe (by rw [natDegree_C, natDegree_X, natDegree_pow, natDegree_X]; decide)
    rw [natDegree_add_eq_left_of_natDegree_lt hLt, natDegree_pow, natDegree_X]
  have hf : f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) X := by
    simp only [f, p, degreeTwoX, map_add, map_pow, map_mul, ratFunc_C_map_algebraMap]
    change _ = (_ + algebraMap K (RatFunc K) a * RatFunc.X + _) / RatFunc.X
    simp only [a, map_mul, map_sub, map_ofNat, map_one, RatFunc.algebraMap_X]
  rw [hf, horizontalDegree_fraction p X monic_X hC, hD, natDegree_X]
  decide

private theorem degreeThreeQuotientX_finrank :
    let f := degreeThreeQuotientX (algebraMap K (RatFunc K) b) (RatFunc.X : RatFunc K)
    Module.finrank (IntermediateField.adjoin K {f}) (RatFunc K) = 3 := by
  intro f
  let g : K[X] := X - C 1
  let q := g ^ 2
  let t := 14 * b - 6
  let u := 16 * b - 8
  let p : K[X] := X * q + C t * g + C u
  have hu : u ≠ 0 := by
    intro h
    have he : b = 1 / 2 := by linear_combination h / 16
    norm_num [he] at hb
  have hC : IsCoprime p q :=
    (isCoprime_X_sub_C_of_eval_ne_zero p 1 (by simpa [p, q, g] using hu)).pow_right
  have hMonic : g.Monic := monic_X_sub_C 1
  have hG : g.natDegree = 1 := natDegree_X_sub_C 1
  have hQD : q.natDegree = 2 := by rw [show q = g ^ 2 from rfl, natDegree_pow, hG]
  have hP : p.natDegree = 3 := by
    rw [show p = X * q + C t * g + C u from rfl, natDegree_add_C]
    have hXQ : (X * q : K[X]).natDegree = 3 := by
      rw [natDegree_X_mul (hMonic.pow 2).ne_zero, hQD]
    have hLe : (C t * g : K[X]).natDegree ≤ (C t).natDegree + g.natDegree := natDegree_mul_le
    have hLT : (C t * g : K[X]).natDegree < (X * q : K[X]).natDegree :=
      lt_of_le_of_lt hLe (by rw [natDegree_C, hG, hXQ]; decide)
    rw [natDegree_add_eq_left_of_natDegree_lt hLT, hXQ]
  have hf : f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q := by
    simp only [f, p, q, g, degreeThreeQuotientX, map_add, map_sub, map_mul, map_pow,
      ratFunc_C_map_algebraMap, map_one, t, u, map_ofNat]
    rfl
  rw [hf, horizontalDegree_fraction p q (hMonic.pow 2) hC, hP, hQD]
  decide

/-- The scaled horizontal degree-three formula generates a subfield of index
three in the rational function field. -/
theorem degreeThreeX_finrank :
    let f := degreeThreeX (algebraMap K (RatFunc K) b) (RatFunc.X : RatFunc K)
    Module.finrank (IntermediateField.adjoin K {f}) (RatFunc K) = 3 := by
  intro f
  let g := degreeThreeQuotientX (algebraMap K (RatFunc K) b) (RatFunc.X : RatFunc K)
  let d : K := -2 / 3
  let r : K := 4 * (b - 1) / 3
  have hf : f = algebraMap K (RatFunc K) d * g + algebraMap K (RatFunc K) r := by
    simp only [f, degreeThreeX, d, r, g, map_div₀, map_neg, map_mul, map_sub, map_ofNat, map_one]
  have hd : algebraMap K (RatFunc K) d ≠ 0 :=
    (_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr (by norm_num [d])
  have hE : IntermediateField.adjoin K {f} = IntermediateField.adjoin K {g} := by
    apply le_antisymm
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      rw [hf]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self K g)) (IntermediateField.algebraMap_mem _ _)
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      have hg : g = (f - algebraMap K (RatFunc K) r) / algebraMap K (RatFunc K) d := by
        rw [hf, add_sub_cancel_right, mul_div_cancel_left₀ _ hd]
      rw [hg]
      exact div_mem (sub_mem (IntermediateField.mem_adjoin_simple_self K f)
        (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _)
  rw [hE]
  exact degreeThreeQuotientX_finrank hb

end AnabelianGeometry.PuncturedElliptic
