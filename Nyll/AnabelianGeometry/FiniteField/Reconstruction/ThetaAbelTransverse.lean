/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaHeadMatrix
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaTailGauss

/-! # The differential test on an ordered cyclic Abel fiber -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F] {n m : ℕ}
  {W : Divisor K F} {A : Fin 3 → Divisor K F} {C : Cells n → Divisor K F}

private theorem surjective_ordered_iff (hw : IsCanonicalClass W) (x : OrderedSupport m A C) :
    (∀ s, Function.Surjective (tailEvaluation W (rowTail (orderedPoints x) s))) ↔
      (∀ j, ReducedStar (mainClass m A x.1.val.1 x.1.val.2 j)) ∧
        ∀ i, ReducedStar (cellClass C x.1.val.1 x.1.val.2 i) := by
  rw [Sum.forall]
  apply and_congr
  · apply forall_congr'
    intro j
    rw [rowTail_orderedPoints_inl]
    exact tailEvaluation_surjective_iff (x.1.val.1 j) hw
      (x.1.property.1 j).1 (x.2.1 j).property
  · apply forall_congr'
    intro i
    rw [rowTail_orderedPoints_inr]
    exact tailEvaluation_surjective_iff (x.1.val.2 i) hw
      (x.1.property.2 i).1 (x.2.2 i).property

private theorem kernel_ordered_iff (hw : IsCanonicalClass W) (x : OrderedSupport m A C)
    (hx : ∀ j, ReducedStar (mainClass m A x.1.val.1 x.1.val.2 j))
    (ht : ∀ i, ReducedStar (cellClass C x.1.val.1 x.1.val.2 i))
    {α : Fin 3 → LSpace W}
    (ha : ∀ j, IsGaussSection (mainClass m A x.1.val.1 x.1.val.2 j) (α j))
    {β : Cells n → LSpace W}
    (hb : ∀ i, IsGaussSection (cellClass C x.1.val.1 x.1.val.2 i) (β i)) :
    (∀ b : Rows n → K, (∀ s γ, tailEvaluation W (rowTail (orderedPoints x) s) γ = 0 →
      distinguishedForm W x.1.val.1 x.1.val.2 s b γ = 0) → b = 0) ↔
      (headMatrix x.1.val.1 x.1.val.2 α β).det ≠ 0 := by
  rw [← headMatrix_test_iff]
  refine forall_congr' fun b => imp_congr_left (forall_congr' fun s => ?_)
  cases s with
  | inl j =>
    rw [rowTail_orderedPoints_inl, Sum.elim_inl]
    exact tail_kernel_test_iff (x.1.val.1 j) hw (hx j) (x.2.1 j).property (ha j) _
  | inr i =>
    rw [rowTail_orderedPoints_inr, Sum.elim_inr]
    exact tail_kernel_test_iff (x.1.val.2 i) hw (ht i) (x.2.2 i).property (hb i) _

/-- For a coefficient divisible by the characteristic, injectivity of the
differential is exactly the transversality test on the underlying support point. -/
theorem abelIndependent_orderedPoints_iff (hm : (m : K) = 0)
    (hw : IsCanonicalClass W) (x : OrderedSupport m A C) :
    AbelIndependent m W (orderedPoints x) ↔ Transverse m W A C x.1.val.1 x.1.val.2 := by
  rw [abelIndependent_iff hm, mainHead_orderedPoints, cellHead_orderedPoints,
    surjective_ordered_iff hw]
  by_cases hr : (∀ j, ReducedStar (mainClass m A x.1.val.1 x.1.val.2 j)) ∧
      ∀ i, ReducedStar (cellClass C x.1.val.1 x.1.val.2 i)
  · choose α ha using fun j => (hr.1 j).1.exists_gaussSection (x.1.val.1 j) hw
    choose β hb using fun i => (hr.2 i).1.exists_gaussSection (x.1.val.2 i) hw
    rw [and_iff_right hr]
    exact (kernel_ordered_iff hw x hr.1 hr.2 ha hb).trans
      (transverse_iff_auxiliary_det_ne_zero hw hr.1 hr.2 ha hb (incidenceBlock x.1.val.1 β)).symm
  · exact iff_of_false (fun h => hr h.1) (fun h => hr ⟨h.1, fun i => (h.2.2 i).1⟩)

end AlgebraicCurve.Divisor.ThetaCycle
