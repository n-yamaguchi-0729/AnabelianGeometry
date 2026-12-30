/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAbelPoints
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaRowElimination
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaTailEvaluation

/-! # Linear test for the differential of the cyclic Abel map -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open LSpace

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] {n m : ℕ}

/-- The linear form contributed by the distinguished points of a row,
when the coefficient of the auxiliary sums vanishes in the field. -/
noncomputable def distinguishedForm (W : Divisor K F)
    (P : Fin 3 → Place K F) (Z : Cells n → Place K F) :
    Rows n → (Rows n → K) → Module.Dual K (LSpace W)
  | .inl j, b => b (.inl j) • evalAtPoint W (P j) -
      b (.inl (j + 1)) • evalAtPoint W (P (j + 1))
  | .inr i, b => b (.inl i.1) • evalAtPoint W (P i.1) +
      b (.inr i) • evalAtPoint W (Z i)

theorem distinguishedForm_zero (W : Divisor K F) (P : Fin 3 → Place K F)
    (Z : Cells n → Place K F) (s : Rows n) : distinguishedForm W P Z s 0 = 0 := by
  cases s <;> simp only [distinguishedForm, Pi.zero_apply, zero_smul, sub_zero, add_zero]

/-- Injectivity of the differential written in the chosen point frames. -/
def AbelIndependent (m : ℕ) (W : Divisor K F)
    (u : Columns (genusFF K F) n → Place K F) : Prop :=
  ∀ v : Columns (genusFF K F) n → K, (∀ s : Rows n, ∀ α : LSpace W,
    ∑ c, (coefficients (genusFF K F) n m s c : K) * v c * evalAtPoint W (u c) α = 0) →
      v = 0

/-- The contribution of the auxiliary sums disappears without imposing
any separability condition on the multiplication map. -/
theorem differential_row_eq (hm : (m : K) = 0) (W : Divisor K F)
    (u : Columns (genusFF K F) n → Place K F) (v : Columns (genusFF K F) n → K)
    (s : Rows n) (α : LSpace W) :
    ∑ c, (coefficients (genusFF K F) n m s c : K) * v c * evalAtPoint W (u c) α =
      (∑ a : Fin (genusFF K F - 1), v (s, a.succ) * tailEvaluation W (rowTail u s) α a) +
        distinguishedForm W (mainHead u) (cellHead u) s (fun r => v (r, 0)) α := by
  refine Eq.trans (b := rowCombination (genusFF K F) n m
    (fun c => v c * evalAtPoint W (u c) α) s) ?_ ?_
  · rw [rowCombination_eq_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [zsmul_eq_mul, mul_assoc]
  · cases s with
    | inl j =>
      simp only [rowCombination, nsmul_eq_mul, hm, zero_mul, add_zero, distinguishedForm,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, mainHead, tailEvaluation,
        LinearMap.pi_apply, rowTail, add_sub_assoc]
    | inr i =>
      simp only [rowCombination, distinguishedForm, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, mainHead, cellHead, tailEvaluation, LinearMap.pi_apply, rowTail, add_assoc]

/-- The linear test splits into full rank in every tail and a kernel
test on the remaining distinguished coordinates. -/
theorem abelIndependent_iff (hm : (m : K) = 0) (W : Divisor K F)
    (u : Columns (genusFF K F) n → Place K F) :
    AbelIndependent m W u ↔
      (∀ s, Function.Surjective (tailEvaluation W (rowTail u s))) ∧
        ∀ b : Rows n → K, (∀ s α, tailEvaluation W (rowTail u s) α = 0 →
          distinguishedForm W (mainHead u) (cellHead u) s b α = 0) → b = 0 := by
  simp only [AbelIndependent, differential_row_eq hm]
  exact row_elimination_iff (fun s => tailEvaluation W (rowTail u s))
    (distinguishedForm W (mainHead u) (cellHead u))
    (distinguishedForm_zero W (mainHead u) (cellHead u))

end AlgebraicCurve.Divisor.ThetaCycle
