/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.AlgebraicFunctions.SimpleFibers
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Tactic.Ring

/-!
# Divided differences in the value variable

On the graph of a function continuous at `z₀`, factor the difference
between the values at `g(z)` and `g(z₀)` without dividing by their
difference. The factor is continuous at `z₀` and equals the partial
derivative in the second variable there.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Polynomial

variable {K E : Type*} [Field K] [NontriviallyNormedField E] [Algebra K E]

/-- Holding the second coordinate fixed gives a differentiable
function of the parameter. -/
theorem differentiable_evalPair_left (P : K[X][X]) (w : E) :
    Differentiable E (fun z ↦ evalPair z w P) := by
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [evalPair_C]
    exact a.differentiable_aeval
  | add P Q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    simp only [map_mul, evalPair_X] at ih ⊢
    exact ih.mul_const w

/-- Continuous divided difference along the graph in the second
variable. This factorization includes points where `g z = g z₀`. -/
theorem exists_continuous_divided_difference (P : K[X][X]) {g : E → E} {z₀ : E}
    (hc : ContinuousAt g z₀) :
    ∃ B : E → E, ContinuousAt B z₀ ∧ B z₀ = evalPair z₀ (g z₀) (derivative P) ∧
      ∀ z, evalPair z (g z) P = evalPair z (g z₀) P + (g z - g z₀) * B z := by
  induction P using Polynomial.induction_on with
  | C a =>
    refine ⟨fun _ ↦ 0, continuousAt_const, ?_, fun z ↦ ?_⟩
    · rw [derivative_C, map_zero]
    · rw [evalPair_C, evalPair_C, mul_zero, add_zero]
  | add P Q hp hq =>
    obtain ⟨B, hB, hb, he⟩ := hp
    obtain ⟨D, hD, hd, hf⟩ := hq
    refine ⟨fun z ↦ B z + D z, hB.add hD, ?_, fun z ↦ ?_⟩
    · rw [map_add, map_add, ← hb, ← hd]
    · rw [map_add, map_add, he, hf]
      ring
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    let Q := C a * X ^ n
    obtain ⟨B, hB, hb, he⟩ := ih
    refine ⟨fun z ↦ B z * g z + evalPair z (g z₀) Q,
      (hB.mul hc).add ((differentiable_evalPair_left Q _ z₀).continuousAt), ?_, fun z ↦ ?_⟩
    · rw [derivative_mul, derivative_X, mul_one, map_add, map_mul, evalPair_X, ← hb]
    · rw [map_mul, map_mul (evalPair z (g z₀)), evalPair_X, evalPair_X, he]
      unfold Q
      ring

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
