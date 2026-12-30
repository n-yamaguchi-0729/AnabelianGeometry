/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalCycle
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCellEvaluation
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCycleSupport

/-! # Transversality of a cyclic theta fiber with auxiliary cells -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] {n : ℕ}

/-- All ordered theta coordinates are regular and reduced, the main
conormal determinant is nonzero and all auxiliary evaluations are nonzero. -/
def Transverse (m : ℕ) (W : Divisor K F) (A : Fin 3 → Divisor K F)
    (C : Cells n → Divisor K F) (P : Fin 3 → Place K F) (Z : Cells n → Place K F) : Prop :=
  (∀ j, ReducedStar (mainClass m A P Z j)) ∧ ¬ IsCriticalCycle W (mainClass m A P Z) P ∧
    ∀ i, ReducedStar (cellClass C P Z i) ∧ GoodCell (cellClass C P Z i) (Z i)

/-- A nonempty cyclic theta fiber whose conormal equations are transverse
at every point. Its finiteness is a consequence of the differential criterion. -/
def TransverseFiber (m : ℕ) (W : Divisor K F) (A : Fin 3 → Divisor K F)
    (C : Cells n → Divisor K F) : Prop :=
  (support m A C).Nonempty ∧
    ∀ P Z, (P, Z) ∈ support m A C → Transverse m W A C P Z

variable {m : ℕ} {W : Divisor K F} {A : Fin 3 → Divisor K F} {C : Cells n → Divisor K F}

/-- Finiteness together with transversality implies admissibility for the
comparison of support sizes. -/
theorem TransverseFiber.admissible (h : TransverseFiber m W A C)
    (hf : (support m A C).Finite) : Admissible m A C := by
  refine ⟨hf, ?_⟩
  rintro ⟨P, Z⟩ ht
  obtain ⟨hx, -, hc⟩ := h.2 P Z ht
  exact ⟨hx, fun i => (hc i).1⟩

variable [Algebra.EssFiniteType K F]

open LSpace

/-- For arbitrary representatives of the Gauss lines on the reduced regular
loci, the conormal determinant gives exactly the transversality criterion. -/
theorem transverse_iff_auxiliary_det_ne_zero (hw : IsCanonicalClass W)
    {P : Fin 3 → Place K F} {Z : Cells n → Place K F}
    (hx : ∀ j, ReducedStar (mainClass m A P Z j))
    (ht : ∀ i, ReducedStar (cellClass C P Z i))
    {α : Fin 3 → LSpace W} (ha : ∀ j, IsGaussSection (mainClass m A P Z j) (α j))
    {β : Cells n → LSpace W} (hb : ∀ i, IsGaussSection (cellClass C P Z i) (β i))
    (B : Matrix (Cells n) (Fin 3) K) :
    Transverse m W A C P Z ↔
      (Matrix.fromBlocks (cyclicConormal P α) 0 B
        (Matrix.diagonal fun i => evalAtPoint W (Z i) (β i))).det ≠ 0 := by
  rw [Transverse, and_iff_right hx,
    cyclicConormal_auxiliary_det_ne_zero_iff hw (fun i => (hx i).1) ha P]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  rw [and_iff_right (ht i), goodCell_iff_eval_ne_zero _ hw (ht i).1 (hb i)]

end AlgebraicCurve.Divisor.ThetaCycle
