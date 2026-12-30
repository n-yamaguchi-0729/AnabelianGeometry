/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAbelDifferential
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaTransverseFiber
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Conormal matrix on the distinguished point coordinates -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open LSpace

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] {n : ℕ} {W : Divisor K F}

private theorem cyclicConormal_mulVec (P : Fin 3 → Place K F) (α : Fin 3 → LSpace W)
    (v : Fin 3 → K) (j : Fin 3) :
    (cyclicConormal P α).mulVec v j =
      evalAtPoint W (P j) (α j) * v j - evalAtPoint W (P (j + 1)) (α j) * v (j + 1) := by
  let a (r s : Fin 3) := evalAtPoint W (P s) (α r)
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · change a 0 0 * v 0 + -a 0 1 * v 1 + 0 * v 2 = a 0 0 * v 0 - a 0 1 * v 1
    ring
  · change 0 * v 0 + a 1 1 * v 1 + -a 1 2 * v 2 = a 1 1 * v 1 - a 1 2 * v 2
    ring
  · change -a 2 0 * v 0 + 0 * v 1 + a 2 2 * v 2 = a 2 2 * v 2 - a 2 0 * v 0
    ring

/-- Auxiliary rows use one main distinguished point apiece. -/
noncomputable def incidenceBlock (P : Fin 3 → Place K F) (β : Cells n → LSpace W) :
    Matrix (Cells n) (Fin 3) K :=
  Matrix.of fun i => Pi.single i.1 (evalAtPoint W (P i.1) (β i))

private theorem incidenceBlock_mulVec (P : Fin 3 → Place K F) (β : Cells n → LSpace W)
    (v : Fin 3 → K) (i : Cells n) :
    (incidenceBlock P β).mulVec v i = evalAtPoint W (P i.1) (β i) * v i.1 := by
  change dotProduct (Pi.single i.1 (evalAtPoint W (P i.1) (β i))) v = _
  rw [single_dotProduct]

/-- The square matrix after the independent tail variables have been eliminated. -/
noncomputable def headMatrix (P : Fin 3 → Place K F) (Z : Cells n → Place K F)
    (α : Fin 3 → LSpace W) (β : Cells n → LSpace W) : Matrix (Rows n) (Rows n) K :=
  Matrix.fromBlocks (cyclicConormal P α) 0 (incidenceBlock P β)
    (Matrix.diagonal fun i => evalAtPoint W (Z i) (β i))

/-- Each row of the matrix is the corresponding distinguished form
applied to the chosen Gauss representative. -/
theorem headMatrix_mulVec (P : Fin 3 → Place K F) (Z : Cells n → Place K F)
    (α : Fin 3 → LSpace W) (β : Cells n → LSpace W) (b : Rows n → K) (s : Rows n) :
    (headMatrix P Z α β).mulVec b s = distinguishedForm W P Z s b (Sum.elim α β s) := by
  rw [headMatrix, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
  cases s with
  | inl j =>
    rw [Sum.elim_inl, Sum.elim_inl, cyclicConormal_mulVec, distinguishedForm,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, Function.comp_apply, Function.comp_apply]
    ring
  | inr i =>
    rw [Sum.elim_inr, Sum.elim_inr, Pi.add_apply, incidenceBlock_mulVec,
      Matrix.mulVec_diagonal, distinguishedForm, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, Function.comp_apply, Function.comp_apply]
    ring

/-- The residual kernel test is equivalent to nonsingularity of the head matrix. -/
theorem headMatrix_test_iff (P : Fin 3 → Place K F) (Z : Cells n → Place K F)
    (α : Fin 3 → LSpace W) (β : Cells n → LSpace W) :
    (∀ b : Rows n → K, (∀ s, distinguishedForm W P Z s b (Sum.elim α β s) = 0) → b = 0) ↔
      (headMatrix P Z α β).det ≠ 0 := by
  constructor
  · intro h he
    obtain ⟨b, hb, h₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    apply hb
    apply h
    intro s
    rw [← headMatrix_mulVec, h₀, Pi.zero_apply]
  · intro h b hb
    by_contra hn
    apply h
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨b, hn, ?_⟩
    funext s
    rw [headMatrix_mulVec, hb, Pi.zero_apply]

end AlgebraicCurve.Divisor.ThetaCycle
