/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Tactic.Ring

/-! # Fractional linear generators of a rational function field -/

@[expose] public section

open IntermediateField

namespace RatFunc

variable {K : Type*} [Field K]

private theorem variable_not_constant :
    (X : RatFunc K) ∉ (⊥ : IntermediateField K (RatFunc K)) := by
  intro hx
  obtain ⟨u, hu⟩ := IntermediateField.mem_bot.mp hx
  apply RatFunc.transcendental_X (K := K)
  rw [← hu]
  exact isAlgebraic_algebraMap u

/-- A nonsingular fractional linear coordinate detects the whole function field
inside any intermediate field containing it. -/
theorem mem_X_of_mem_fractionalLinear (a b c d : K) (det : a * d - b * c ≠ 0)
    (E : IntermediateField K (RatFunc K))
    (hf : (C a * X + C b) / (C c * X + C d) ∈ E) : (X : RatFunc K) ∈ E := by
  have independent : (C a * C d : RatFunc K) ≠ C b * C c := by
    rw [← map_mul, ← map_mul]
    exact fun eq => det (sub_eq_zero.mpr (C_injective eq))
  have den : (C c * X + C d : RatFunc K) ≠ 0 := by
    intro vanishes
    by_cases zero : (C c : RatFunc K) = 0
    · rw [zero, zero_mul, zero_add] at vanishes
      exact independent (by rw [zero, vanishes, mul_zero, mul_zero])
    · apply variable_not_constant (K := K)
      have atRoot : (X : RatFunc K) = -C d / C c := by
        apply (eq_div_iff zero).mpr
        rw [mul_comm]
        exact eq_neg_of_add_eq_zero_left vanishes
      rw [atRoot]
      exact div_mem (neg_mem ((⊥ : IntermediateField K (RatFunc K)).algebraMap_mem d))
        ((⊥ : IntermediateField K (RatFunc K)).algebraMap_mem c)
  let y : RatFunc K := (C a * X + C b) / (C c * X + C d)
  have cleared : y * (C c * X + C d) = C a * X + C b := div_mul_cancel₀ _ den
  have line : X * (C a - y * C c) = y * C d - C b := by
    calc
      _ = (C a * X + C b) - y * (C c * X + C d) + (y * C d - C b) := by ring
      _ = _ := by rw [cleared, sub_self, zero_add]
  have slope : C a - y * C c ≠ 0 := by
    intro flat
    rw [flat, mul_zero] at line
    apply independent
    rw [sub_eq_zero.mp flat, ← sub_eq_zero.mp line.symm]
    ring
  have constants (k : K) : C k ∈ E := E.algebraMap_mem k
  have recover := (eq_div_iff slope).mpr line
  rw [recover]
  exact div_mem (sub_mem (mul_mem hf (constants d)) (constants b))
    (sub_mem (constants a) (mul_mem hf (constants c)))

end RatFunc

namespace AlgebraicCurves.Foundations.Algebra.Proofs.RatFunc_exists_algEquiv_apply_X_eq_moebius

namespace RatFunc

open _root_.RatFunc

variable {K : Type*} [Field K]

theorem moebius_aux (a b c d : K) (hdet : a * d - b * c ≠ 0) :
    ∃ φ : RatFunc K ≃ₐ[K] RatFunc K,
      φ RatFunc.X = (RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C c * RatFunc.X + RatFunc.C
        d) := by
  let y : RatFunc K := (RatFunc.C a * RatFunc.X + RatFunc.C b) /
    (RatFunc.C c * RatFunc.X + RatFunc.C d)
  have generates (E : IntermediateField K (RatFunc K)) (h : y ∈ E) :
      (RatFunc.X : RatFunc K) ∈ E := mem_X_of_mem_fractionalLinear a b c d hdet E h
  have free : Transcendental K y := by
    apply transcendental_of_ne_C
    rintro ⟨k, hk⟩
    apply variable_not_constant (K := K)
    apply generates
    rw [hk]
    exact (⊥ : IntermediateField K (RatFunc K)).algebraMap_mem k
  have full : K⟮y⟯ = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X (K := K), adjoin_simple_le_iff]
    exact generates _ (mem_adjoin_simple_self K y)
  let changeCoord := (algEquivOfTranscendental y free).trans (equivOfEq full)
  exact ⟨changeCoord.trans topEquiv, algEquivOfTranscendental_X y free⟩

end RatFunc

theorem _root_.RatFunc.exists_algEquiv_apply_X_eq_moebius {K : Type*} [Field K] (a b c d : K) (hdet
  : a * d - b * c ≠ 0) : ∃ φ : RatFunc K ≃ₐ[K] RatFunc K, φ RatFunc.X = (RatFunc.C a * RatFunc.X +
  RatFunc.C b) / (RatFunc.C c * RatFunc.X + RatFunc.C d) :=
  RatFunc.moebius_aux a b c d hdet

end AlgebraicCurves.Foundations.Algebra.Proofs.RatFunc_exists_algEquiv_apply_X_eq_moebius
