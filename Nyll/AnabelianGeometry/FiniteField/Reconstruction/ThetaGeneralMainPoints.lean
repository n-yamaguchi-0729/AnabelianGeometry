/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalChoices
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalCycle
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaMovingPoint
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaTailGauss
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # General point triples for a fixed triple of theta coordinates -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Filter LSpace

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {W : Divisor K F} {k : ℕ}

/-- If the first and third Gauss sections are separated by an evaluation,
the cyclic determinant is nonzero at a general triple of points. -/
theorem eventually_noncritical_of_separated (hw : IsCanonicalClass W)
    {X : Fin 3 → Divisor K F} (hx : ∀ j, IsThetaStar (X j))
    {α : Fin 3 → LSpace W} (ha : ∀ j, IsGaussSection (X j) (α j))
    (R : Place K F) (hr : evalAtPoint W R (α 0) ≠ 0) (hz : evalAtPoint W R (α 2) = 0) :
    ∀ᶠ Q in cofinite, ∀ᶠ S in cofinite, ∀ᶠ P in cofinite,
      ¬ IsCriticalCycle W X ![P, Q, S] := by
  refine (eventually_evalAtPoint_ne_zero (ha 1).1).mono fun Q hQ => ?_
  refine (eventually_evalAtPoint_ne_zero (ha 2).1).mono fun S hS => ?_
  let a := evalAtPoint W Q (α 1) * evalAtPoint W S (α 2)
  let b := evalAtPoint W Q (α 0) * evalAtPoint W S (α 1)
  let δ := a • α 0 - b • α 2
  have hd : δ.val ≠ 0 := by
    intro he
    have ht : a • α 0 - b • α 2 = 0 := Subtype.ext he
    have hv := congrArg (evalAtPoint W R) ht
    rw [map_sub, map_smul, map_smul, hz, smul_zero, sub_zero, smul_eq_mul, map_zero] at hv
    exact mul_ne_zero (mul_ne_zero hQ hS) hr hv
  refine (eventually_evalAtPoint_ne_zero hd).mono ?_
  intro P hP hc
  apply hP
  have he := (isCriticalCycle_iff hw hx ha ![P, Q, S]).mp hc
  rw [cyclicConormal_det] at he
  change evalAtPoint W P (α 0) * evalAtPoint W Q (α 1) * evalAtPoint W S (α 2) -
    evalAtPoint W Q (α 0) * evalAtPoint W S (α 1) * evalAtPoint W P (α 2) = 0 at he
  unfold δ a b
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linear_combination he

/-- A single marked point in the third row avoiding the first Gauss
section gives the required separation. -/
theorem eventually_noncritical_of_tail (p : Place K F) (hw : IsCanonicalClass W)
    {t : Fin 3 → Fin (k + 1) → Place K F} (ht : ∀ j, ReducedStar (tupleDivisor (t j)))
    {α : LSpace W} (ha : IsGaussSection (tupleDivisor (t 0)) α)
    (hn : evalAtPoint W (t 2 0) α ≠ 0) :
    ∀ᶠ Q in cofinite, ∀ᶠ S in cofinite, ∀ᶠ P in cofinite,
      ¬ IsCriticalCycle W (fun j => tupleDivisor (t j)) ![P, Q, S] := by
  obtain ⟨β, hb⟩ := (ht 1).1.exists_gaussSection p hw
  obtain ⟨γ, hc⟩ := (ht 2).1.exists_gaussSection p hw
  have hg : ∀ j, IsGaussSection (tupleDivisor (t j)) (![α, β, γ] j) := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
  have hz : evalAtPoint W (t 2 0) γ = 0 :=
    (tail_kernel_test_iff p hw (ht 2)
      (mem_own_completeLinearSystem (tupleDivisor_nonneg (t 2))) hc
      (evalAtPoint W (t 2 0))).mp (fun _ h => congrFun h 0)
  exact eventually_noncritical_of_separated hw (fun j => (ht j).1) hg (t 2 0) hn hz

end AlgebraicCurve.Divisor.ThetaCycle
