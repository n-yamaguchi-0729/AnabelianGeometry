/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGaussSection
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.LinearCombination

/-! # The three-point critical equation in arbitrary characteristic -/

@[expose] public section

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] {W : Divisor K F}

/-- Six entries of the three conormal equations for a cyclic difference of points.
At each point the same local trivialization is used in its two rows. -/
noncomputable def cyclicConormal (P : Fin 3 → Place K F) (α : Fin 3 → LSpace W) :
    Matrix (Fin 3) (Fin 3) K :=
  !![evalAtPoint W (P 0) (α 0), -evalAtPoint W (P 1) (α 0), 0;
     0, evalAtPoint W (P 1) (α 1), -evalAtPoint W (P 2) (α 1);
     -evalAtPoint W (P 0) (α 2), 0, evalAtPoint W (P 2) (α 2)]

/-- The determinant vanishes exactly on the cyclic product relation. -/
theorem cyclicConormal_det (P : Fin 3 → Place K F) (α : Fin 3 → LSpace W) :
    (cyclicConormal P α).det =
      evalAtPoint W (P 0) (α 0) * evalAtPoint W (P 1) (α 1) * evalAtPoint W (P 2) (α 2) -
      evalAtPoint W (P 1) (α 0) * evalAtPoint W (P 2) (α 1) * evalAtPoint W (P 0) (α 2) := by
  rw [Matrix.det_fin_three]
  simp only [cyclicConormal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply]
  ring

/-- A triple of regular theta classes is critical at the chosen three points
when the cyclic conormal equation holds for their Gauss sections. -/
def IsCriticalCycle (W : Divisor K F) (X : Fin 3 → Divisor K F) (P : Fin 3 → Place K F) :
    Prop :=
  ∃ α : Fin 3 → LSpace W, (∀ i, IsGaussSection (X i) (α i)) ∧
    (cyclicConormal P α).det = 0

variable [Algebra.EssFiniteType K F]

/-- The critical equation is independent of representatives of the three Gauss lines. -/
theorem isCriticalCycle_iff (hw : IsCanonicalClass W) {X : Fin 3 → Divisor K F}
    (hx : ∀ i, IsThetaStar (X i)) {α : Fin 3 → LSpace W}
    (hα : ∀ i, IsGaussSection (X i) (α i)) (P : Fin 3 → Place K F) :
    IsCriticalCycle W X P ↔ (cyclicConormal P α).det = 0 := by
  refine ⟨?_, fun h => ⟨α, hα, h⟩⟩
  rintro ⟨β, hβ, h⟩
  choose c _hne hc using fun i => (hβ i).proportional (P 0) hw (hx i) (hα i)
  rw [cyclicConormal_det] at h ⊢
  simp only [← hc, map_smul, smul_eq_mul]
  linear_combination c 0 * c 1 * c 2 * h

/-- After adjoining auxiliary rows whose derivatives in the first three
equations vanish, nonsingularity is equivalent to the original cyclic
test and nonvanishing of the diagonal auxiliary evaluations. -/
theorem cyclicConormal_auxiliary_det_ne_zero_iff {I : Type*} [Fintype I] [DecidableEq I]
    (hw : IsCanonicalClass W) {X : Fin 3 → Divisor K F}
    (hx : ∀ i, IsThetaStar (X i)) {α : Fin 3 → LSpace W}
    (hα : ∀ i, IsGaussSection (X i) (α i)) (P : Fin 3 → Place K F)
    (C : Matrix I (Fin 3) K) (d : I → K) :
    (Matrix.fromBlocks (cyclicConormal P α) 0 C (Matrix.diagonal d)).det ≠ 0 ↔
      ¬ IsCriticalCycle W X P ∧ ∀ i, d i ≠ 0 := by
  rw [isCriticalCycle_iff hw hx hα, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_diagonal, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left]

end AlgebraicCurve.Divisor
